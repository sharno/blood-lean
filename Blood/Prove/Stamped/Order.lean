import Blood.Prove.Stamped.Wrap
import Blood.Prove.Witness.Offsets

namespace Blood.Prove.Stamped
open Witness

/-- A one-variable affine operand with unit coefficient. -/
structure Operand where
  /-- Identifier used by the difference-constraint graph. -/
  root : UInt32
  /-- Displacement in the source expression. -/
  offset : Int64
deriving Repr, DecidableEq

/-- Mathematical evaluation for a particular execution. -/
def Operand.eval (env : UInt32 → Int) (p : Operand) : Int :=
  env p.root + p.offset.toInt

/-- Subtraction needs the reversed inequality, including offsets. -/
def orderGoal (left right : Operand) : Guard :=
  ⟨right.root, right.offset, left.root, left.offset, .inclusive⟩

/-- Independently check the evidence for the relational input. A
non-representable query or a failed replay confers no permission. -/
def orderProof (facts : List Guard) (ids : List UInt32) (left right : Operand) : Bool :=
  let edges := facts.filterMap Guard.edge
  (orderGoal left right).query.any (fun goal => check edges edges.length goal ids)

variable {facts : List Guard} {ids : List UInt32} {left right : Operand}
  {env : UInt32 → Int}

theorem orderProof_sound (known : ∀ g ∈ facts, g.Holds env)
    (accepted : orderProof facts ids left right = true) :
    right.eval env ≤ left.eval env := by
  simp only [orderProof, Option.any_eq_true] at accepted
  obtain ⟨_, found, checked⟩ := accepted
  exact guards_imply known found checked

/-- The conclusion can be consumed without assuming a trustworthy
ordering oracle. The evidence has to start at the subtrahend. -/
theorem witnessed_sub {s t : Span} {r q : Range} {w : UInt8}
    (a : s.decode = some r) (b : t.decode = some q) (good : r.Good)
    (hx : r.Holds (left.eval env)) (hy : q.Holds (right.eval env))
    (known : ∀ g ∈ facts, g.Holds env) :
    (checkSub w false (orderProof facts ids left right) s t).Sound
      ((format w false).Fits (left.eval env - right.eval env)) :=
  sub_sound a b good hx hy (orderProof_sound known)

end Blood.Prove.Stamped
