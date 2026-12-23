import Blood.Scalar.Source
import Tests.MoreGraphs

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
def definitions : List Definition :=
  [sliceRead, wrapped, checkedAdd, quotient, maximum, shifted] ++ more.map Prod.fst

private def keep (f : Definition) : String :=
  let args := match f.abi with
    | .unary => "1u64"
    | .binary => "6u64, 2u64"
    | .slice => "[1u64, 0u64], 0u64"
  "    let _ = " ++ f.name ++ "(" ++ args ++ ")\n"

-- Only the exported definitions carry semantics here. The driver
-- keeps them reachable when compiling an executable.
private def driver : String :=
  "pub fn main() {\n" ++
  "    let _ = checkedAdd(1u64)\n" ++
  "    let _ = wrapped(5u64)\n" ++
  "    let _ = quotient(4u64, 2u64)\n" ++
  "    let _ = shifted(1u64, 0u64)\n" ++
  "    let _ = maximum(42u64, 7u64)\n" ++
  "    let _ = sliceRead([7u64, 8u64], 0u64)\n" ++
  String.join (more.map fun p => keep p.1) ++
  "    ()\n}\n"

set_option maxRecDepth 8192 in
theorem exact_source :
    "namespace probe;\n" ++ String.join (definitions.map Definition.render) ++ driver =
    include_str "../bridge/ir/input/functions.blood" := by decide +kernel

end Blood.Scalar.Sample
