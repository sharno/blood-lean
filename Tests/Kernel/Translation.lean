import Tests.Kernel.Tagged

namespace Blood.Prove.Numeric.Kernel.Tagged
open Stamped

/-- The four translation routines and the numeric library they call. -/
def declarations := Tests.sources ++ spanSources.take 4

/-- All compiled procedures after adding the four span operations. -/
def library := translate :: wraps :: shift :: family :: verified

theorem exact_library : build declarations = some library := by
  rw [declarations, extend_build Kernel.exact_library]
  reuse family_link
  reuse shift_link
  reuse wraps_link
  reuse translate_link
  rfl

theorem total : Total library := by
  simp only [Total, library, List.forall_mem_cons]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, Kernel.total⟩

variable {s t : Span} {r q : Range} {off : Int64}

theorem same_family (left : s.decode = some r) (right : t.decode = some q) :
    execute declarations family.header (s, t, ()) = some true ↔ r.fmt = q.fmt := by
  erw [execute_eq (proc := family) exact_library rfl, ← family_exact left right]
  exact ⟨Option.some.inj, congrArg some⟩

theorem no_wrap (decoded : s.decode = some r) (good : r.Good) :
    execute declarations wraps.header (s, off, ()) = some false ↔
      ∀ v, r.Holds v → r.fmt.Fits (v + off.toInt) := by
  erw [execute_eq (proc := wraps) exact_library rfl, ← translate_iff good, ← move_exact decoded good]
  exact ⟨Option.some.inj, congrArg some⟩

theorem exact_translation (decoded : s.decode = some r) (good : r.Good) :
    execute declarations translate.header (s, off, ()) = some (some t) ↔
      (∀ v, r.Holds v → r.fmt.Fits (v + off.toInt)) ∧
        t.decode = some (r.translate off.toInt) := by
  erw [execute_eq (proc := translate) exact_library rfl, ← shift_exact decoded good]
  exact ⟨Option.some.inj, congrArg some⟩

theorem rejection (decoded : s.decode = some r) (good : r.Good) :
    execute declarations translate.header (s, off, ()) = some none ↔
      ¬r.fmt.Fits (r.lo + off.toInt) ∨ ¬r.fmt.Fits (r.hi + off.toInt) := by
  erw [execute_eq (proc := translate) exact_library rfl, ← shift_failure decoded good]
  exact ⟨Option.some.inj, congrArg some⟩

theorem floating (float : s.decode = none) (off : Int64) :
    execute declarations translate.header (s, off, ()) =
      some (if off = 0 then some s else none) := by
  erw [execute_eq (proc := translate) exact_library rfl, ← float_shift float]
  rfl

end Blood.Prove.Numeric.Kernel.Tagged
