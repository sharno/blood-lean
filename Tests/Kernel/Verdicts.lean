import Tests.Kernel.Wrap
import Blood.Prove.Stamped.Order

namespace Blood.Prove.Numeric.Kernel.Verdicts
open Blood.Surface.Tests Stamped

/-- All 33 selected declarations in topological order. -/
def declarations := Transfers.declarations ++ spanSources.drop 8

theorem all_sources : declarations = Tests.sources ++ spanSources := by
  rw [declarations, Transfers.declarations, List.append_assoc, List.take_append_drop]

/-- The implementations of all 33 entry points. -/
def library := Tagged.subtraction :: Tagged.addition :: Tagged.ne :: Transfers.library

theorem exact_library : build declarations = some library := by
  rw [declarations, extend_build Transfers.exact_library]
  reuse Tagged.ne_link
  reuse Tagged.addition_link
  reuse Tagged.subtraction_link
  rfl

theorem preserves : Preserves library := by
  simp only [library, preserves_cons]
  exact ⟨fun _ _ => ⟨_, rfl, True.intro⟩, fun _ _ => ⟨_, rfl, True.intro⟩,
    Tagged.ne_preserves, Transfers.preserves⟩

theorem sound {h : Header} (known : h ∈ library.map Procedure.header)
    {args : Frame h.params} (ok : ValidFrame h.params args) :
    ∃ value, execute declarations h args = some value ∧ h.result.Valid value :=
  execute_preserves exact_library preserves known ok

variable {s t : Span} {r q : Range} {w : UInt8} {signed ordered : Bool} {x y : Int}

theorem disequality (a : s.decode = some r) (b : t.decode = some q)
    (good : r.Good) (same : r.fmt = q.fmt) (single : q.lo = q.hi) :
    (execute declarations Tagged.ne.header (s, t, ())).map (NeResult.apply r) =
      some ((exclude r q.lo).interval r) := by
  erw [execute_eq (proc := Tagged.ne) exact_library rfl]
  exact tightenNe_image a b good same single

theorem addition (a : s.decode = some r) (b : t.decode = some q)
    (hx : r.Holds x) (hy : q.Holds y) :
    ∃ v : Verdict, execute declarations Tagged.addition.header (w, signed, s, t, ()) = some v ∧
      v.Sound ((format w signed).Fits (x + y)) := by
  erw [execute_eq (proc := Tagged.addition) exact_library rfl]
  exact ⟨_, rfl, add_sound a b hx hy⟩

theorem subtraction (a : s.decode = some r) (b : t.decode = some q)
    (good : r.Good) (hx : r.Holds x) (hy : q.Holds y) (relation : ordered = true → y ≤ x) :
    ∃ v : Verdict,
      execute declarations Tagged.subtraction.header (w, signed, s, t, ordered, ()) = some v ∧
        v.Sound ((format w signed).Fits (x - y)) := by
  erw [execute_eq (proc := Tagged.subtraction) exact_library rfl]
  exact ⟨_, rfl, sub_sound a b good hx hy relation⟩

/-- No external Boolean premise is needed for an unsigned subtraction
with a checked certificate. Unsuccessful replay still permits a verdict
based on the intervals alone. -/
theorem subtraction_checked {left right : Operand} {env : UInt32 → Int}
    {facts : List Witness.Guard} (ids : List UInt32)
    (a : s.decode = some r) (b : t.decode = some q) (good : r.Good)
    (hx : r.Holds (left.eval env)) (hy : q.Holds (right.eval env))
    (known : ∀ g ∈ facts, g.Holds env) :
    ∃ v : Verdict, execute declarations Tagged.subtraction.header
        (w, false, s, t, orderProof facts ids left right, ()) = some v ∧
      v.Sound ((format w false).Fits (left.eval env - right.eval env)) := by
  erw [execute_eq (proc := Tagged.subtraction) exact_library rfl]
  exact ⟨_, rfl, witnessed_sub a b good hx hy known⟩

end Blood.Prove.Numeric.Kernel.Verdicts
