import Blood.Compiler.Infer.Zonk.Memo
import Blood.Compiler.Infer.Intern.Variable

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)

/-- Failure alternatives visible to the caller of zonk. The batch
entry point catches the first two and forwards the third one. -/
inductive Error where
  /-- A bad ID, missing provenance or malformed cycle. -/
  | malformed
  /-- An unbound class and its immutable source origin. -/
  | unresolved (v : Var) (origin : Origin)
  /-- Failure from signature interning. -/
  | unsupported (reason : Unsupported)
deriving DecidableEq

/-- The inference cache is distinct from the type interner. Compression
can change links but cannot write either of these two caches. -/
structure State (ι : Type) where
  /-- Union-find, journal and immutable variable columns. -/
  arena : Arena
  /-- Type rows. Closed replacements may be appended. -/
  nodes : List Ty
  /-- The checker's interning cache. -/
  index : ι
  /-- Only zonking uses these generation stamps. -/
  memo : Memo

/-- The caller sees writes on either exit. An absent execution is
distinct from a handled or propagated Blood failure. -/
abbrev Result (ι α : Type) := Except Error α × State ι

/-- Contract of a recursive call on one type ID. -/
abbrev Go (ι : Type) := State ι → TypeId → Option (Result ι TypeId)

variable {ι : Type}

/-- Re-read the original diagnostic even on a memo hit. -/
def unresolved (a : Arena) (v : Var) : Error :=
  if v.index ≥ a.table.rows.slots.length then .malformed
  else match a.origins[v.index]? with
    | some o => .unresolved v o
    | none => .malformed

/-- Find the unbound class that owns an inference row. -/
def unbound (a : Arena) (v : Var) : Error × Arena :=
  if v.index ≥ a.table.rows.slots.length then (.malformed, a)
  else
    let (root, post) := a.lookup v
    (unresolved post root, post)

/-- Both recursive failures and leaf failures are cached. A rejected
interning operation passes through the catch with its state intact. -/
def failAt (s : State ι) (r : TypeId) (e : Error) : Option (Result ι TypeId) :=
  let mark := match e with
    | .malformed => s.memo.put r.index .malformed
    | .unresolved v _ => s.memo.put r.index (.unresolved v)
    | .unsupported _ => s.memo
  some (.error e, { s with memo := mark })

/-- The success store goes to the resolved input slot. -/
def done (s : State ι) (r y : TypeId) : Option (Result ι TypeId) :=
  some (.ok y, { s with memo := s.memo.put r.index (.done y) })

/-- Recursive calls receive the state left by the previous child.
The implementation delays building a replacement vector until the
first change. Here the full vector is the functional specification. -/
def visit (go : Go ι) : List Nat → State ι → Option (Result ι (List Nat))
  | [], s => some (.ok [], s)
  | i :: rest, s => do
    match ← go s ⟨i⟩ with
    | (.error e, post) => return (.error e, post)
    | (.ok y, post) =>
      match ← visit go rest post with
      | (.error e, after) => return (.error e, after)
      | (.ok ys, after) => return (.ok (y.index :: ys), after)

/-- Rebuild only on a changed edge. Interning can return a previous
ID or append one new row. It can also reject a type of excessive size. -/
def rebuild (emit : Interner ι) (s : State ι) (r : TypeId) (row : Ty)
    (kids : List Nat) : Option (Result ι TypeId) := do
  if kids = row.children then done s r r
  else
    let changed ← row.withChildren kids
    let (answer, ns, ix) ← emit s.nodes s.index changed
    let post := { s with nodes := ns, index := ix }
    match answer with
    | .ok y => done post r y
    | .error e => return (.error (.unsupported e), post)

/-- Evaluate a cache miss. A leaf never pushes an active marker. -/
def miss (emit : Interner ι) (go : Go ι) (s : State ι) (r : TypeId) (row : Ty) : Option (Result ι TypeId) := do
  match variableOf row with
  | some v =>
    let (e, a) := unbound s.arena v
    failAt { s with arena := a } r e
  | none =>
    if row.children.isEmpty then done s r r
    else
      match ← visit go row.children { s with memo := s.memo.put r.index .active } with
      | (.error e, post) => failAt post r e
      | (.ok kids, post) => rebuild emit post r row kids

/-- All memo keys use the resolved ordinal. -/
def inspect (emit : Interner ι) (go : Go ι) (s : State ι) (r : TypeId) : Option (Result ι TypeId) := do
  let some row := s.nodes[r.index]? | return (.error .malformed, s)
  let (slot, memo) ← s.memo.openAt r.index
  let current := { s with memo }
  match slot with
  | .fresh => miss emit go current r row
  | .active | .malformed => return (.error .malformed, current)
  | .unresolved v => return (.error (unresolved s.arena v), current)
  | .done t => return (.ok t, current)

/-- One call resolves the head even if that key turns out to be cached. -/
def step (emit : Interner ι) (go : Go ι) (s : State ι) (x : TypeId) : Option (Result ι TypeId) :=
  let (r, a) := s.arena.resolve s.nodes x
  inspect emit go { s with arena := a } r

/-- Only nested constructor visits consume the stack-depth bound. -/
def walk (emit : Interner ι) : Nat → Go ι
  | 0 => fun _ _ => none
  | n+1 => step emit (walk emit n)

end Blood.Compiler.Infer.Zonk
