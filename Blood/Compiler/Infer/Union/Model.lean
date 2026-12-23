import Blood.Compiler.Infer.Resolve.Fixed
import Blood.Compiler.Infer.Union.Kind

namespace Blood.Compiler.Infer

/-- Failure payloads returned by the inference routines. -/
inductive UnifyErr where
  /-- Incompatible type IDs in original argument order. -/
  | mismatch (left right : TypeId)
  /-- Incompatible view access. -/
  | viewMismatch (left right : TypeId)
  /-- A binding would place its variable in its own type. -/
  | cycle (root : Var) (ty : TypeId)
deriving Repr, DecidableEq

/-- Partial effects survive either outcome until the caller rolls back. -/
abbrev Attempt := Except UnifyErr Unit × Arena

/-- The two root rows after the rank comparison. -/
structure Pairing where
  /-- Surviving representative. -/
  parent : Var
  /-- Variable to redirect. -/
  child : Var
  /-- Contents at the parent index before union. -/
  high : Cell
  /-- Contents at the child index before union. -/
  low : Cell
deriving DecidableEq, Repr

namespace Pairing

/-- On equal ranks the first representative wins. -/
def order (l r : Var) (x y : Cell) : Pairing :=
  if x.rank < y.rank then ⟨r, l, y, x⟩ else ⟨l, r, x, y⟩

/-- Failure, unchanged slot, or replacement slot. Bound roots and
malformed links pass through the default arm in the Blood routine. -/
def plan (p : Pairing) : Except Unit (Option Slot) := do
  match p.high.slot, p.low.slot with
  | .unbound o pk, .unbound _ ck =>
    let some joined := pk.join ck | throw ()
    return if joined = pk then none else some (.unbound o joined)
  | .link _, _ | .bound _, _ | .unbound .., .link _ | .unbound .., .bound _ => return none

/-- Both writes to the winning row share one undo record. -/
def winner (p : Pairing) (next : Option Slot) : Cell :=
  ⟨next.getD p.high.slot, if p.high.rank = p.low.rank then p.high.rank + 1 else p.high.rank⟩

/-- Avoid logging the winning row unless a field changes. -/
def update (p : Pairing) (a : Arena) (next : Option Slot) : Table :=
  if next.isSome || decide (p.high.rank = p.low.rank) then
    a.table.wrote p.parent.index p.high (p.winner next)
  else a.table

/-- The losing row changes only its slot. -/
def attach (p : Pairing) (a : Arena) (next : Option Slot) : Arena :=
  let t := p.update a next
  { a with table := t.wrote p.child.index p.low ⟨.link p.parent, p.low.rank⟩ }

/-- Root substitution on the old partition. -/
def rename (p : Pairing) (r : Var) : Var := if r = p.child then p.parent else r

end Pairing

namespace Arena

/-- Preserve the diagnostic id fallback even for a short name vector. -/
def name (a : Arena) (v : Var) : TypeId := a.tys[v.index]?.getD ⟨0⟩

/-- The mismatch uses the original left and right roots regardless
of which rank won. On failure even the journal is left as found. -/
def combine (a : Arena) (l r : Var) (p : Pairing) : Attempt :=
  match p.plan with
  | .error () => (.error (.mismatch (a.name l) (a.name r)), a)
  | .ok next => (.ok (), p.attach a next)

/-- Equality and bounds checks precede all root writes. -/
def unionRoots (a : Arena) (l r : Var) : Attempt :=
  if l = r then (.ok (), a) else
    match a.table.rows.read l.index, a.table.rows.read r.index with
    | some x, some y => a.combine l r (.order l r x y)
    | none, _ | some _, none => (.ok (), a)

/-- A second find observes compression from the first. -/
def unionVars (a : Arena) (x y : Var) : Attempt :=
  let (l, b) := a.lookup x
  let (r, c) := b.lookup y
  c.unionRoots l r

end Arena
end Blood.Compiler.Infer
