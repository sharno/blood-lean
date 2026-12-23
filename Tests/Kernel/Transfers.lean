import Tests.Kernel.Reflect
import Blood.Prove.Numeric.Contract

namespace Blood.Prove.Numeric.Kernel.Transfers
open Blood.Surface.Tests Stamped

/-- The complete input of the first eight span transfers and their callees. -/
def declarations := Tests.sources ++ spanSources.take 8

/-- The mathematical meanings of the thirty procedures in the group. -/
def library := Tagged.hull :: Tagged.reflect :: Tagged.constant :: Tagged.scale ::
  Tagged.library

theorem exact_library : build declarations = some library := by
  rw [declarations, extend_build Kernel.exact_library]
  reuse Tagged.family_link
  reuse Tagged.shift_link
  reuse Tagged.wraps_link
  reuse Tagged.translate_link
  reuse Tagged.scale_link
  reuse Tagged.constant_link
  reuse Tagged.reflect_link
  reuse Tagged.hull_link
  rfl

private theorem scalar : Preserves verified := by
  simp only [Preserves, verified, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  repeat' first
    | apply And.intro
    | exact fun _ _ => ⟨_, rfl, True.intro⟩
    | exact fun _ _ => ⟨_, rfl, fun _ _ => True.intro⟩

theorem preserves : Preserves library := by
  simp only [library, Tagged.library, preserves_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, scalar⟩
  · exact fun ⟨s, t, _⟩ ok => valid_join (s := s) (t := t) ok.1 ok.2.1
  · exact fun ⟨c, s, _⟩ ok => valid_reflect (s := s) ok.2.1 c
  · exact fun _ _ => ⟨_, rfl, fun _ _ => True.intro⟩
  · exact fun ⟨s, k, _⟩ ok => valid_scale (s := s) ok.1 k
  · exact fun ⟨s, off, _⟩ ok => valid_translate (s := s) ok.1 off
  · exact fun _ _ => ⟨_, rfl, True.intro⟩
  · exact fun ⟨s, off, _⟩ ok => ⟨_, rfl, valid_shift (s := s) ok.1 off⟩
  · exact fun _ _ => ⟨_, rfl, True.intro⟩

/-- No trap on inputs satisfying the span invariant. All resulting
integer spans also satisfy it, including those inside optional results. -/
theorem sound {h : Header} (known : h ∈ library.map Procedure.header)
    {args : Frame h.params} (ok : ValidFrame h.params args) :
    ∃ value, execute declarations h args = some value ∧ h.result.Valid value :=
  execute_preserves exact_library preserves known ok

variable {s t out : Span} {a b : Range}

theorem singleton (left : s.decode = some a) (v : Int64) :
    execute declarations Tagged.constant.header (s, ()) = some (some v) ↔
      a.lo = a.hi ∧ a.lo = v.toInt := by
  erw [execute_eq (proc := Tagged.constant) exact_library rfl, ← point_exact left]
  exact ⟨Option.some.inj, congrArg some⟩

theorem union (left : s.decode = some a) (right : t.decode = some b) :
    (execute declarations Tagged.hull.header (s, t, ())).map (·.bind Span.decode) =
      some (if a.fmt.sign = b.fmt.sign then some (hull a b) else none) := by
  erw [execute_eq (proc := Tagged.hull) exact_library rfl]
  exact congrArg some (join_exact left right)

theorem scaled (decoded : s.decode = some a) (good : a.Good) (k : Int64) :
    execute declarations Tagged.scale.header (s, k, ()) = some (some out) ↔
      1 ≤ k.toInt ∧ (∀ v, a.Holds v → a.fmt.Fits (v * k.toInt)) ∧
        out.decode = some (a.scale k.toInt) := by
  erw [execute_eq (proc := Tagged.scale) exact_library rfl]
  exact scale_exact decoded good

theorem reflected (decoded : s.decode = some a) (good : a.Good) (c : Int64) :
    execute declarations Tagged.reflect.header (c, s, ()) = some (some out) ↔
      a.fmt.admits c.toInt ∧ (∀ v, a.Holds v → a.fmt.Fits (c.toInt - v)) ∧
        out.decode = some (a.reflect c.toInt) := by
  erw [execute_eq (proc := Tagged.reflect) exact_library rfl]
  exact reflect_exact decoded good

end Blood.Prove.Numeric.Kernel.Transfers
