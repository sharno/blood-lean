import Blood.Compiler.Types.Closed

/-! One step of Blood's type comparison. Numeric IDs are interpreted against
their respective tables. Nominal identity is left to the caller. -/
namespace Blood.Compiler.Types

/-- How a leading shared reference is treated. -/
inductive Rule where
  /-- A view can be read as its underlying value. -/
  | collapse
  /-- Writes, moves and impl headers preserve viewness. -/
  | distinct
  /-- Structural equality as written in the IR. -/
  | exact
deriving DecidableEq

/-- `TyStep` is an instruction to the caller. Success at a container head
still requires checking every child. -/
inductive Answer where
  /-- Mismatched shapes or a missing row. -/
  | differ
  /-- Identical leaf, with no outstanding obligations. -/
  | same
  /-- Check one pair under the specified rule. -/
  | kid (left right : Nat) (rule : Rule)
  /-- Check this many indexed pairs exactly. -/
  | kids (count : Nat)
  /-- Resolve both names, then check this many exact pairs. -/
  | nominal (count : Nat)
deriving DecidableEq

/-- The local dispatch after the two bounds checks. Equality on a group
compares the entire binder list and the closure's forwarding bit. -/
def compareLayer (x y : Nat) (rule : Rule) : Layer → Layer → Answer
  | .view i, .view j => .kid i j rule
  | .view i, _ => if rule = .collapse then .kid i y rule else .differ
  | _, .view j => if rule = .collapse then .kid x j rule else .differ
  | .atom a, .atom b => if a = b then .same else .differ
  | .single a i, .single b j => if a = b then .kid i j .exact else .differ
  | .group a xs, .group b ys =>
      if a = b ∧ xs.length = ys.length then .kids xs.length else .differ
  | .nominal a _ xs, .nominal b _ ys =>
      if a = b ∧ xs.length = ys.length then .nominal xs.length else .differ
  | .atom _, _ | .single .., _ | .group .., _ | .nominal .., _ | .infer _, _ => .differ

/-- Compare across two type arenas. Even equal indices can name different types. -/
def step (a : List Ty) (x : Nat) (b : List Ty) (y : Nat) (rule : Rule) : Answer :=
  match a[x]?, b[y]? with
  | some p, some q => compareLayer x y rule p.layer q.layer
  | none, _ | _, none => .differ

/-- Interpret a nominal response using the caller's resolved paths.
`none` signals a mismatch. The walker compares each pending pair exactly. -/
def expand {δ : Type} [DecidableEq δ] (name : Path → δ) (a : List Ty) (x : Nat)
    (other : Path → δ) (b : List Ty) (y : Nat) : Option (List (Nat × Nat)) :=
  let pairs := fun n => (List.range n).map fun i => (Ty.kid a x i, Ty.kid b y i)
  match step a x b y .exact with
  | .differ => none
  | .same => some []
  | .kid i j _ => some [(i, j)]
  | .kids n => some (pairs n)
  | .nominal n => do
    let p ← a[x]?
    let q ← b[y]?
    if p.layer.label name = q.layer.label other then some (pairs n) else none

/-- Distinct and Exact have the same subproblems. Distinct can travel
through a matched view, but never below any other constructor. -/
def Answer.strict : Answer → Answer
  | .kid x y .distinct => .kid x y .exact
  | .kid x y .exact => .kid x y .exact
  | .kid x y .collapse => .kid x y .collapse
  | .differ => .differ
  | .same => .same
  | .kids n => .kids n
  | .nominal n => .nominal n

theorem strict_layer (x y : Nat) (p q : Layer) :
    (compareLayer x y .distinct p q).strict = compareLayer x y .exact p q := by
  cases p <;> cases q <;> simp only [compareLayer] <;> try rfl
  all_goals split <;> rfl

theorem distinct_exact (a b : List Ty) (x y : Nat) :
    (step a x b y .distinct).strict = step a x b y .exact := by
  unfold step
  split
  · exact strict_layer ..
  · rfl
  · rfl

end Blood.Compiler.Types
