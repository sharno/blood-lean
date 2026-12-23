import Blood.Prove.Source.Locals
import Blood.Prove.Witness.Replay

/-! A typed source language for the verifier. Names resolve by lexical
scope. A registered slot can only be read and assigned at its declared
type. The same evidence determines both the printed name and the lookup. -/
namespace Blood.Prove.Source
open Witness

/-- Source types used by the verifier. Lengths stand for the natural
values of u64 arguments, indices, and lengths. -/
inductive Ty where
  /-- Truth value. -/
  | bool
  /-- Unsigned ordinal. -/
  | u32
  /-- Length or position. -/
  | u64
  /-- Signed cost or bound. -/
  | i64
  /-- Difference constraint record. -/
  | edge
  /-- Array of constraints. -/
  | edges
  /-- Array of edge ordinals. -/
  | indices
  /-- Possible signed result. -/
  | checked
  /-- Returned diagnostic or exact cost. -/
  | verdict
deriving DecidableEq, Repr

/-- Semantic type of each source value. -/
@[reducible] def Ty.Val : Ty → Type
  | .bool => Bool
  | .u32 => UInt32
  | .u64 => Nat
  | .i64 => Int64
  | .edge => Edge
  | .edges => List Edge
  | .indices => List UInt32
  | .checked => Option Int64
  | .verdict => Verdict

/-- Names and types in lexical order, innermost first. -/
abbrev Context := List (String × Ty)

/-- The witness interpreter uses the common typed lexical environment. -/
abbrev Env := Environment Ty.Val

end Blood.Prove.Source
