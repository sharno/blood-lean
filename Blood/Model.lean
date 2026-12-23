import Std

/-! A single mutable root with named fields. Paths in a function body are
relative to its parameter. An empty path denotes the entire parameter. -/
namespace Blood

/-- A projection identified by its field name. -/
structure Field where
  /-- Names need only distinguish siblings in the same record. -/
  name : String
deriving DecidableEq, Repr

/-- Outermost field first. The root itself has path `[]`. -/
abbrev Path := List Field

/-- Either path may denote a containing record, including equality. -/
def Overlap (a b : Path) : Prop := a <+: b ∨ b <+: a
  deriving Decidable

/-- The effect of a write is independent of the expression supplying its value.
We allow arbitrary replacements when interpreting the trace. -/
inductive Cmd (n : Nat) where
  /-- Assign to a path relative to the current receiver. -/
  | write (target : Path)
  /-- Execute both commands in order. -/
  | seq (first second : Cmd n)
  /-- Either branch may execute. The checker must account for both. -/
  | choice (left right : Cmd n)
  /-- Pass a subtree to one of the program's functions. -/
  | call (callee : Fin n) (receiver : Path)

/-- A closed set of functions. The index type rules out dangling calls. -/
abbrev Program (n : Nat) := Fin n → Cmd n
/-- Untrusted write claims indexed by the same function IDs as the bodies. -/
abbrev Summary (n : Nat) := Fin n → List Path
/-- Pending commands paired with their absolute receivers, next command first. -/
abbrev Work (n : Nat) := List (Path × Cmd n)

variable {n : Nat}

/-- One operational step, with the absolute paths written during this step.
Execution expands actual bodies and has no access to proposed summaries. -/
inductive Step (p : Program n) : Work n → List Path → Work n → Prop where
  /-- Only assignment emits a write event. -/
  | write {base target rest} :
      Step p ((base, .write target) :: rest) [base ++ target] rest
  /-- Save the second command as a continuation at the same receiver. -/
  | seq {base a b rest} :
      Step p ((base, .seq a b) :: rest) [] ((base, a) :: (base, b) :: rest)
  /-- Take the first alternative and discard the second. -/
  | left {base a b rest} :
      Step p ((base, .choice a b) :: rest) [] ((base, a) :: rest)
  /-- Take the second alternative and discard the first. -/
  | right {base a b rest} :
      Step p ((base, .choice a b) :: rest) [] ((base, b) :: rest)
  /-- Enter the function at the selected subtree, keeping the caller's continuation. -/
  | call {base f receiver rest} :
      Step p ((base, .call f receiver) :: rest) [] ((base ++ receiver, p f) :: rest)

/-- Any finite prefix, even when execution recurses forever. -/
inductive Trace (p : Program n) : Work n → List Path → Prop where
  /-- Stop observing, regardless of whether the program has terminated. -/
  | stop {todo} : Trace p todo []
  /-- Record this step before the rest of the observed writes. -/
  | step {todo next now later} :
      Step p todo now next → Trace p next later → Trace p todo (now ++ later)

end Blood
