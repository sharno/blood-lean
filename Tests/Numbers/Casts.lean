import Tests.Types.Casts
import Blood.Compiler.Own.Numbers.Mode

namespace Blood.Compiler.Own.Numbers.Tests
open Types (Format)

/-- Project the exact discriminant information used by the mode sweep. -/
def project : Ty → Node
  | .int sign bits => .integer ⟨sign, bits⟩
  | .unit | .never | .bool | .float _ | .text | .named .. | .param _ | .slice _
  | .array .. | .tuple _ | .simd .. | .buf _ | .fn .. | .closure .. | .view _ | .mut _
  | .variant .. | .infer _ => .other

/-- One integer test, on the reduced vocabulary. -/
def integer : Option Node → Option Format
  | some (.integer f) => some f
  | none | some .other => none

private theorem projected (a b : Option Ty) :
    Types.Program.widening a b =
      match integer (a.map project), integer (b.map project) with
      | some m, some n => m.widening n
      | _, _ => false := by
  rcases a with _ | ⟨a⟩
  · rfl
  cases a <;> try rfl
  rcases b with _ | ⟨b⟩
  · rfl
  cases b <;> rfl

theorem mode_guard {table : List Ty} {g : Context} {i j a b : Nat}
    (types : g.input.types = table.map project)
    (src : g.input.temps[i]? = some a) (dst : g.input.temps[j]? = some b) :
    Types.Tests.lossless table a b = some (g.forwards i j) := by
  have fmt {k t : Nat} (get : g.input.temps[k]? = some t) :
      g.format (.temp k) = integer (table[t]?.map project) := by
    simp only [Context.format, get, types, List.getElem?_map, Option.bind_eq_bind,
      Option.bind_some]
    cases table[t]?.map project with
    | none => rfl
    | some ty => cases ty <;> rfl
  rw [Types.Tests.lossless_exact, projected, Context.forwards, fmt src, fmt dst]
  cases integer (table[a]?.map project) <;> cases integer (table[b]?.map project) <;> rfl

/-- The parsed lossless cast test characterizes arithmetic identity over
the entire source range. -/
theorem source_cast {table : List Ty} {x y : Nat} {a b : Format}
    (src : table[x]? = some a.node) (dst : table[y]? = some b.node)
    (left : 0 < a.bits) (right : 0 < b.bits) :
    Types.Tests.lossless table x y = some true ↔ ∀ z, a.holds z → b.cast z = z := by
  rw [Types.Tests.lossless_iff src dst left right]
  simp only [Format.cast_eq]

end Blood.Compiler.Own.Numbers.Tests
