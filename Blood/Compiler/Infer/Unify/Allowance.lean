import Blood.Compiler.Infer.Unify.Language

namespace Blood.Compiler.Infer.Unify.Allowance
open Unify.Source (Kind Scope language meaning seen read)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Actions Runtime Routine)

/-- The only receiver mutation in infer_memoize_pair. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Unsigned decrement of the existing allowance field. -/
  | decrement {Γ} (d : Ref "seen" Kind.memo Γ) : Effect Γ none

/-- Keep the compound assignment and unannotated literal in the syntax. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Effect
  erase := fun | .decrement _ => .update .sub (.field (.var "seen") "remaining") (.number "1")

/-- Underflow is unsupported. The surrounding early return will prove
it unreachable for every initial allowance and set of completed pairs. -/
abbrev runtime : Runtime actions where
  toMeaning := meaning
  items := Empty.elim
  payload := Empty.elim
  act := fun
    | .decrement d, env =>
      let m := d.get env
      match m.remaining with
      | 0 => none
      | n+1 => some ((), d.set { m with remaining := n } env)

/-- The comparison cache is the sole mutable argument. -/
def code : Routine actions [("seen", .memo)] (some .bool) where
  visibility := .priv
  name := "infer_memoize_pair"
  passing := fun _ => .mutable
  body :=
    .early rfl (.two .sizeEq (.one .remaining (read "seen")) (.lit .zero)) (.lit (.bool true)) <|
    .seq (.act (.decrement seen)) (.result rfl (.lit (.bool false)))

theorem exact (m : Memo) :
    code.runMut runtime 0 (m, ()) = some (m.spend.1, m.spend.2, ()) := by
  obtain ⟨remaining, solved⟩ := m
  cases remaining <;> rfl

end Blood.Compiler.Infer.Unify.Allowance
