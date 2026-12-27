import Blood.Compiler.Infer.Intern.Checker.Language

namespace Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported)
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed.Control (Actions Output Runtime)

/-- A propagated failure is not an evaluator failure. -/
inductive Payload : Kind → Kind → Type where
  /-- Error channel of the two guards. -/
  | reason : Payload .verdict .error

/-- Restrict effects to the declared arguments, including the
read-only table for both validations. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Ordinal representation check. -/
  | rows {Γ} (table : Ref "table" Kind.types Γ) : Effect Γ (some .verdict)
  /-- Layout check. -/
  | size {Γ} (table : Ref "table" Kind.types Γ) (ix : Ref "ix" Kind.index Γ)
      (node : Ref "node" Kind.node Γ) : Effect Γ (some .verdict)
  /-- The IR interner acts only on the inner field of the checker cache. -/
  | borrow {Γ} (table : Ref "table" Kind.types Γ) (ix : Ref "ix" Kind.index Γ)
      (node : Ref "node" Kind.node Γ) : Effect Γ (some .ty)
  /-- A parsed continuation outside the non-aggregate path. It cannot
  run successfully in this interpreter. -/
  | layout {Γ} (tail : Surface.Expr) : Effect Γ none

/-- Keep the order and passing mode of each argument. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Payload
  Op := Effect
  erase := fun
    | .rows _ => .call (.var "sig_type_rows_fit") (.cons (.var "table") .nil)
    | .size .. => .call (.var "sig_type_size_ok_with") (.cons (.var "table")
        (.cons (.byMut (.var "ix")) (.cons (.var "node") .nil)))
    | .borrow .. => .call (.field (.field (.var "ix") "inner") "intern_borrowed")
        (.cons (.byMut (.var "table")) (.cons (.var "node") .nil))
    | .layout tail => tail

/-- An unsupported aggregate check stops the interpreter instead of
silently allowing a row or producing a fabricated diagnostic. -/
def act {σ : Type} (lib : Library σ) :
    {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment (Value σ) Γ →
      Option (Output (Value σ) k × Environment (Value σ) Γ)
  | _, _, .rows t, env => do return (← lib.rows (t.get env), env)
  | _, _, .size t ix node, env => do
    let (answer, cache) ← lib.size (t.get env) (ix.get env) (node.get env)
    return (answer, ix.set cache env)
  | _, _, .borrow t ix node, env => do
    let out ← lib.borrow (t.get env) (ix.get env).inner (node.get env)
    return (out.id, t.set out.nodes (ix.set { ix.get env with inner := out.index } env))
  | _, _, .layout _, _ => none

/-- The same typed exception passes through both question marks. -/
abbrev runtime {σ : Type} (lib : Library σ) : Runtime actions where
  toMeaning := meaning lib
  act := act lib
  items := Empty.elim
  payload := fun
    | .reason, .ok () => none
    | .reason, .error e => some e

end Blood.Compiler.Infer.Intern.Checker
