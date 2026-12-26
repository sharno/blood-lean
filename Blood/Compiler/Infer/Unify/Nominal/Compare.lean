import Blood.Compiler.Infer.Unify.Language

namespace Blood.Compiler.Infer.Unify.Nominal
open Unify.Source (Scope read language meaning)
open Prove.Source (Ref)
open Prove.Source.Typed (Block)

/-- Two names compared in one signature environment. -/
abbrev args : Scope := [("sigs", .sigs), ("p", .path), ("q", .path)]

/-- Equal spellings avoid all lookups. Distinct nonempty paths are
compared only when both lookups succeed. -/
def comparePaths : Prove.Source.Typed.Function language args .bool :=
  ⟨.pub, "infer_same_nominal",
    .early (.two .slotsEq (read "p") (read "q"))
      (.two .boolEq (.one .forwarded (read "p")) (.one .forwarded (read "q"))) <|
    .early (.either (.two .sizeEq (.one .depth (read "p")) (.lit .zero))
      (.two .sizeEq (.one .depth (read "q")) (.lit .zero))) (.lit (.bool false)) <|
    .value (.casesOf (.two .rows (.two .lookup (read "sigs") (read "p"))
      (.two .lookup (read "sigs") (read "q")))
      (.cons .present (.two .wordEq (read "a") (read "b"))
        (.cons .anyRows (.lit (.bool false)) .nil)))⟩

theorem compare_eq (sigs : Signatures) (p q : Types.Path) :
    comparePaths.body.run meaning (sigs, p, q, ()) = some (sameNominal sigs p q) := by
  simp [comparePaths, Block.run, Prove.Source.Typed.Term.eval, Source.read, Prove.Source.resolve,
    Ref.get, meaning, sameNominal, Prove.Source.Typed.Context.leave]
  by_cases slots : p.slots = q.slots
  · simp [slots]
  · simp [slots]
    cases rowAt sigs p <;> cases rowAt sigs q <;>
      simp [Prove.Source.Typed.Choices.eval, Source.select, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.prepend, Ref.get] <;>
      by_cases hp : p.slots = [] <;> by_cases hq : q.slots = [] <;> simp [hp, hq]

end Blood.Compiler.Infer.Unify.Nominal
