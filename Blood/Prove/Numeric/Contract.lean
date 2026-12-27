import Blood.Prove.Numeric.Execute
import Blood.Prove.Stamped.Validity

namespace Blood.Prove.Numeric
open Stamped

/-- Integer spans are ordered and in range wherever they occur.
The width-independent UnsignedSpan is deliberately unrestricted since
its transfer routines explicitly handle reversed inputs. -/
def Kind.Valid : (k : Kind) → k.Value → Prop
  | .tagged, s => s.Valid
  | .maybe k, v => ∀ x, v = some x → k.Valid x
  | .pair a b, (x, y) => a.Valid x ∧ b.Valid y
  | .neResult, .narrowed s => s.Valid
  | .neResult, .same | .neResult, .conflict => True
  | .tightening, .narrowed a b =>
    (∀ x, a = some x → x.Valid) ∧ (∀ y, b = some y → y.Valid)
  | .tightening, .same | .tightening, .conflict => True
  | .bool, _ | .byte, _ | .uint, _ | .sint, _ | .span, _ | .comparison, _ | .policy, _
  | .arithmetic, _ | .division, _ | .bound, _ | .verdict, _
  | .delta, _ | .ordered, _ | .wide, _ | .mulSub, _ => True

/-- Lift the invariant to a complete set of arguments. -/
def ValidFrame : (Γ : Context) → Frame Γ → Prop
  | [], _ => True
  | (_, k) :: rest, (x, xs) => k.Valid x ∧ ValidFrame rest xs

/-- A valid input returns a valid answer. The answer may itself be
an absent option, an unknown verdict or an explicit contradiction. -/
def Procedure.Preserves (proc : Procedure) : Prop :=
  ∀ args, ValidFrame proc.header.params args →
    ∃ result, proc.body args = some result ∧ proc.header.result.Valid result

/-- One common specification for all callable entries in a library. -/
def Preserves (lib : Library) : Prop := ∀ p ∈ lib, p.Preserves

theorem preserves_cons {p : Procedure} {lib : Library} :
    Preserves (p :: lib) ↔ p.Preserves ∧ Preserves lib :=
  List.forall_mem_cons

theorem execute_preserves {texts : List String} {lib : Library} {h : Header}
    (linked : build texts = some lib) (preserves : Preserves lib)
    (known : h ∈ lib.map Procedure.header) {args : Frame h.params}
    (valid : ValidFrame h.params args) :
    ∃ result, execute texts h args = some result ∧ h.result.Valid result := by
  obtain ⟨p, member, rfl⟩ := List.mem_map.mp known
  rw [execute_member linked member]
  exact preserves p member _ valid

end Blood.Prove.Numeric
