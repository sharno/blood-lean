import Blood.Compiler.Infer.Zonk.Walk

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}

/-- The public entry point avoids allocating a generation on leaves
and unresolved representatives. -/
def singleWith (go : Go ι) (s : State ι) (x : TypeId) : Option (Result ι TypeId) :=
  let (r, a) := s.arena.resolve s.nodes x
  let current := { s with arena := a }
  match s.nodes[r.index]? with
  | none => some (.error .malformed, current)
  | some row =>
    match variableOf row with
    | some v =>
      let (reason, post) := unbound a v
      some (.error reason, { s with arena := post })
    | none =>
      if row.children.isEmpty then some (.ok r, current)
      else go { current with memo := s.memo.start s.nodes.length } r

/-- Depth is fixed before any new type is interned. -/
def single (emit : Interner ι) : Go ι :=
  fun s => singleWith (walk emit (s.nodes.length + 1)) s

/-- One optional batch answer for each flag. A skipped row and an
unresolved row both contribute an absent answer. -/
abbrev Answers := List (Option TypeId)

/-- The checked loop recovers from either local finalization error,
but a signature error aborts the entire batch. -/
def select (go : Go ι) (s : State ι) (i : Nat) (flag : Bool) : Option (Result ι (Option TypeId)) :=
  if flag then do
    match ← go s ⟨i⟩ with
    | (.ok y, p) => return (.ok (some y), p)
    | (.error (.unresolved ..), p) | (.error .malformed, p) => return (.ok none, p)
    | (.error (.unsupported e), p) => return (.error (.unsupported e), p)
  else some (.ok none, s)

/-- Consecutive flagged roots share the same generation. -/
def batchFrom (go : Go ι) : State ι → Nat → List Bool → Option (Result ι Answers)
  | s, _, [] => some (.ok [], s)
  | s, i, flag :: rest => do
    match ← select go s i flag with
    | (.error e, p) => return (.error e, p)
    | (.ok answer, p) =>
      match ← batchFrom go p (i+1) rest with
      | (.error e, t) => return (.error e, t)
      | (.ok answers, t) => return (.ok (answer :: answers), t)

/-- Even a batch with no flagged rows begins a new generation. -/
def batch (emit : Interner ι) (s : State ι) (flags : List Bool) : Option (Result ι Answers) :=
  batchFrom (walk emit (s.nodes.length + 1))
    { s with memo := s.memo.start s.nodes.length } 0 flags

/-- The caller may reuse the same objects on either exit. -/
structure Usable (provider : Provider ι) (s : State ι) : Prop where
  /-- Another solve or finalization is structurally well-defined. -/
  body : Body s.nodes s.arena
  /-- The index is still attached. -/
  index : provider.valid s.nodes s.index
  /-- A generation can be safely allocated, even after failure. -/
  memo : s.memo.Valid

theorem Safe.usable (h : Safe c s) : Usable c.provider s := ⟨h.body, h.index, h.stamps⟩

/-- Freeze the caller's original substitutions. -/
def Usable.context {provider : Provider ι} (valid : Usable provider s) : Context ι :=
  ⟨s.nodes, s.arena, valid.body, provider⟩

/-- Public postcondition shared by the single and batch interfaces. -/
def Finishes {α : Type} (c : Context ι) (s : State ι)
    (spec : Except Error α → State ι → Prop) (run : Option (Result ι α)) : Prop :=
  ∃ out p, run = some (out, p) ∧ Change s p ∧ Usable c.provider p ∧
    p.nodes.length ≤ 2 * c.nodes.length ∧ spec out p

/-- In particular, malformed results are impossible for a valid ID. -/
inductive Decision (c : Context ι) (x : TypeId) : Except Error TypeId → State ι → Prop where
  /-- A fully closed image. -/
  | done {p : State ι} {y : TypeId} (image : Image c.nodes c.arena p.nodes x y) :
      Decision c x (.ok y) p
  /-- A unique first unresolved variable, with its immutable origin. -/
  | blocked {p : State ι} {v : Var} {o : Origin} (first : Blocked c.nodes c.arena x v)
      (origin : c.arena.origins[v.index]? = some o) :
      Decision c x (.error (.unresolved v o)) p
  /-- A specific failed interning operation. -/
  | refused {p : State ι} {e : Unsupported} (cause : Refused c p e) :
      Decision c x (.error (.unsupported e)) p

theorem Report.decision {out : Except Error TypeId}
    (report : Report c stack (fun ns y => Image c.nodes c.arena ns x y)
      (Blocked c.nodes c.arena x) out p) : Decision c x out p := by
  cases report with
  | ok _ image => exact .done image
  | unresolved _ bad origin => exact .blocked bad origin
  | refused _ cause => exact .refused cause

end Blood.Compiler.Infer.Zonk
