import Blood.Compiler.Infer.Unify.Language
import Blood.Compiler.Infer.Unify.Vector.Pairs
import Blood.Compiler.Types.Program.Binders

namespace Blood.Compiler.Infer.Unify.Vector
open Unify.Source (Scope read language meaning)
open Prove.Source (Ref)
open Prove.Source.Typed (Block)

/-- Both parameter lists are visible throughout the binder comparison. -/
abbrev binderArgs : Scope := [("ps", .params), ("qs", .params)]

/-- Only binder modes are inspected at this stage. -/
def mode (ps : Source.Term (("i", .size) :: binderArgs) .params) :
    Source.Term (("i", .size) :: binderArgs) .binder :=
  .one .mode (.two .paramAt ps (read "i"))

/-- A length mismatch rejects before the first access. The loop
returns false at the first difference, true only on fallthrough. -/
def binders : Prove.Source.Typed.Function language binderArgs .bool :=
  let n : Source.Term binderArgs .size := .one .paramCount (read "ps")
  let m : Source.Term binderArgs .size := .one .paramCount (read "qs")
  ⟨.priv, "infer_binders_same", .value <|
    .choose (.two .sizeNe n m) (.lit (.bool false))
      (.first "i" (.lit .zero) n
        (.one .neg (.two .modeEq (mode (read "ps")) (mode (read "qs"))))
        (.lit (.bool false)) (.lit (.bool true)))⟩

/-- The two interpreter vocabularies share the same first-difference
theorem, including the proof that each access is in range. -/
theorem binders_eq (ps qs : Params) : binders.body.run meaning (ps, qs, ()) =
    some (decide (ps.map Prod.fst = qs.map Prod.fst)) := by
  simp [binders, Block.run, Prove.Source.Typed.Term.eval, mode, Source.read,
    Prove.Source.resolve, Ref.get, meaning, Option.bind_assoc]
  by_cases eq : ps.length = qs.length
  · obtain ⟨out, answer, result⟩ := Types.Program.first_diff (ps := ps) (qs := qs)
      (start := 0) List.drop_zero List.drop_zero eq
    rw [ite_eq_left eq]
    erw [answer]
    rw [Option.bind_some]
    cases out <;> simp_all
  · have no : ps.map Prod.fst ≠ qs.map Prod.fst :=
      fun h => eq (by simpa using congrArg List.length h)
    simp [eq, no]

end Blood.Compiler.Infer.Unify.Vector
