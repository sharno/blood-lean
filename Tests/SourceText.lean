import Blood.Scalar.Source

namespace Blood.Scalar.Sample

/-- A word subscript into the argument slice. -/
def sliceRead : Definition :=
  ⟨"sliceRead", .slice, .checked, .read (.var .index)⟩

/-- Modular successor. -/
def wrapped : Definition :=
  ⟨"wrapped", .unary, .wrap, .binary .add (.var .only) (.lit 1)⟩

/-- Checked successor. -/
def checkedAdd : Definition :=
  ⟨"checkedAdd", .unary, .checked, .binary .add (.var .only) (.lit 1)⟩

/-- A quotient with an arbitrary divisor. -/
def quotient : Definition :=
  ⟨"quotient", .binary, .checked, .binary .div (.var .left) (.var .right)⟩

/-- Both arms read a parameter. -/
def maximum : Definition :=
  ⟨"maximum", .binary, .checked, .ifGt (.var .left) (.var .right) (.var .left) (.var .right)⟩

/-- Bit mixing following a checked shift. -/
def shifted : Definition :=
  ⟨"shifted", .binary, .checked,
    .binary .bitXor (.binary .shl (.var .left) (.var .right)) (.var .left)⟩

/-- Order in the package passed to the real compiler. -/
def definitions : List Definition := [sliceRead, wrapped, checkedAdd, quotient, maximum, shifted]

-- Only the six exported definitions carry semantics here. The driver
-- keeps them reachable when compiling an executable.
private def driver : String :=
  "pub fn main() {\n" ++
  "    let _ = checkedAdd(1u64)\n" ++
  "    let _ = wrapped(5u64)\n" ++
  "    let _ = quotient(4u64, 2u64)\n" ++
  "    let _ = shifted(1u64, 0u64)\n" ++
  "    let _ = maximum(42u64, 7u64)\n" ++
  "    let _ = sliceRead([7u64, 8u64], 0u64)\n" ++
  "    ()\n}\n"

theorem exact_source :
    "namespace probe;\n" ++ String.join (definitions.map Definition.render) ++ driver =
    include_str "../bridge/ir/input/functions.blood" := by decide +kernel

end Blood.Scalar.Sample
