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

/-- A reference includes evidence that the local is in scope. A nearer
binding of the same name cannot be skipped. -/
inductive Ref (name : String) (t : Ty) : Context → Type where
  /-- The first binding matches. -/
  | head {Γ} : Ref name t ((name, t) :: Γ)
  /-- Look under an unrelated binding. -/
  | tail {Γ other u} (apart : other ≠ name) (rest : Ref name t Γ) :
      Ref name t ((other, u) :: Γ)

/-- Resolve one name, failing also when it has the wrong type. -/
def resolve (name : String) (t : Ty) : (Γ : Context) → Option (Ref name t Γ)
  | [] => none
  | (other, u) :: Γ =>
    if same : other = name then
      if typed : u = t then some (same.symm ▸ typed.symm ▸ Ref.head) else none
    else (resolve name t Γ).map (.tail same)

/-- A stack with a value of exactly the indicated type at every depth. -/
abbrev Env : Context → Type
  | [] => Unit
  | (_, t) :: Γ => t.Val × Env Γ

variable {Γ : Context} {name : String} {t : Ty}

/-- Read a resolved variable. -/
def Ref.get {Γ : Context} : Ref name t Γ → Env Γ → t.Val
  | .head, env => env.1
  | .tail _ rest, env => rest.get env.2

/-- Assign a variable without affecting the other slots. -/
def Ref.set {Γ : Context} : Ref name t Γ → t.Val → Env Γ → Env Γ
  | .head, v, env => (v, env.2)
  | .tail _ rest, v, env => (env.1, rest.set v env.2)

@[simp] theorem Ref.get_set (ref : Ref name t Γ) (v : t.Val) (env : Env Γ) :
    ref.get (ref.set v env) = v := by
  induction ref with
  | head => rfl
  | tail _ _ ih => exact ih env.2

end Blood.Prove.Source
