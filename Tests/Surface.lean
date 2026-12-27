import Blood.Surface.Parse
import Blood.Surface.Locations

/-! The upstream text in bridge/upstream is covered by its MIT license.
All references below use one-based inclusive line numbers. -/
namespace Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

/-- An exact contiguous group of lines, including its final newline. -/
def excerpt (source : String) (first last : Nat) : String :=
  let lines := source.toList.splitOn '\n'
  String.ofList (List.intercalate ['\n'] ((lines.drop (first-1)).take (last+1-first)) ++ ['\n'])

private def grammar := include_str "../bridge/upstream/grammar.blood"

private def rows : List (Op × String × String) :=
  [(.or, "Or", "Or"), (.and, "And", "And"), (.eq, "Eq", "Eq"), (.ne, "Ne", "Ne"),
   (.lt, "Lt", "Lt"), (.le, "Le", "Le"), (.gt, "Gt", "Gt"), (.ge, "Ge", "Ge"),
   (.bitOr, "BitOr", "Pipe"), (.bitXor, "BitXor", "Caret"), (.bitAnd, "BitAnd", "Amp"),
   (.shl, "Shl", "Shl"), (.shr, "Shr", "Shr"), (.add, "Add", "Plus"), (.sub, "Sub", "Minus"),
   (.mul, "Mul", "Star"), (.div, "Div", "Slash"), (.rem, "Rem", "Percent")]

private def operatorInfo : String :=
  let arm := fun (op, key, punct) =>
    "        std.meta.BinOp." ++ key ++ " => (" ++ toString (Op.level op) ++
      ", Punct." ++ punct ++ ")\n"
  "pub fn pratt_binop_info(op: std.meta.BinOp) -> (u64, Punct) {\n    match op {\n" ++
    String.join (rows.map arm) ++ "    }\n}\n"

theorem covers (op : Op) : op ∈ rows.map Prod.fst := by cases op <;> decide
theorem precedence : operatorInfo = excerpt grammar 7 28 := by decide +kernel

example : excerpt grammar 72 72 = "pub const PRATT_IS_LEVEL: u64 = 3;\n" := by decide +kernel

example : parseExpr "s is Span.Float32 | Span.Float64 || b" =
    some (.binary .or (.isTag (.var "s") (.binary .bitOr
        (.field (.var "Span") "Float32") (.field (.var "Span") "Float64"))) (.var "b")) := by
  decide +kernel

example : parseExpr "k is .Some(v) && v == 0" =
    some (.binary .and (.isTag (.var "k") (.call (.implicitTag "Some")
      (.cons (.var "v") .nil))) (.binary .eq (.var "v") (.number "0"))) := by decide +kernel

example : parseExpr "R { .., x }" = none := by decide +kernel

example : parseExpr "x - y - z" =
    some (.binary .sub (.binary .sub (.var "x") (.var "y")) (.var "z")) := by decide +kernel

example : parseExpr "a == 0 || b <= max / a" =
    some (.binary .or (.binary .eq (.var "a") (.number "0"))
      (.binary .le (.var "b") (.binary .div (.var "max") (.var "a")))) := by decide +kernel

example : parseExpr "a.wrapping_add(b)" =
    some (.call (.field (.var "a") "wrapping_add") (.cons (.var "b") .nil)) := by decide +kernel

example : parseExpr "f\n(x)" = none := by decide +kernel
example : parseExpr "x\n.value" = some (.field (.var "x") "value") := by decide +kernel
example : parseExpr "x\n.None" = none := by decide +kernel
example : parseExpr "f(x" = none := by decide +kernel
example : parseExpr "x + (y * z)" 1 = none := by decide +kernel
example : parseExpr "x = bad" = none := by decide +kernel
example : parse "pub fn f(x: u64) -> u64 { x } junk" = none := by decide +kernel
example : parse "pub fn f(x: u64) -> u64 { x $ }" = none := by decide +kernel

/-- The unmodified file from compiler/prove. -/
def kernel := include_str "../bridge/upstream/kernel.blood"

/-- Selected numeric kernel declarations in source order. -/
def sites : List Site :=
  [⟨"cmp_flip", 70, 76⟩, ⟨"signed_max", 82, 82⟩,
   ⟨"signed_min", 83, 83⟩, ⟨"unsigned_max", 84, 84⟩,
   ⟨"sat_add_u", 85, 85⟩, ⟨"sat_sub_u", 86, 86⟩,
   ⟨"uspan_meet", 105, 109⟩, ⟨"uspan_join", 112, 114⟩,
   ⟨"uspan_cmp_bound", 118, 131⟩, ⟨"uspan_arith", 136, 159⟩,
   ⟨"uspan_div_rem", 164, 184⟩, ⟨"sat_add_i", 185, 185⟩,
   ⟨"sub_wraps", 186, 186⟩, ⟨"add_i64", 187, 187⟩,
   ⟨"sub_i64", 188, 188⟩, ⟨"mul_i64", 191, 199⟩,
   ⟨"floor_div_pos", 202, 207⟩, ⟨"ceil_div_pos", 210, 215⟩,
   ⟨"is_pow2_i64", 218, 222⟩, ⟨"shift_u", 232, 236⟩,
   ⟨"shift_i", 238, 241⟩, ⟨"bias_i64", 371, 371⟩, ⟨"unbias_i64", 374, 374⟩,
   ⟨"exact_delta", 385, 398⟩, ⟨"edge_weight", 402, 408⟩]

/-- Declarations with field bindings, guards, payloads or tag tests. -/
def directSites : List Site :=
  [⟨"same_int_family", 224, 230⟩,
   ⟨"shift_span", 244, 249⟩,
   ⟨"move_wraps", 252, 267⟩,
   ⟨"shift_span_exact", 270, 273⟩,
   ⟨"scale_span_exact", 276, 294⟩,
   ⟨"span_point", 297, 302⟩,
   ⟨"reflect_span", 305, 318⟩,
   ⟨"join_span", 327, 337⟩,
   ⟨"tighten_ne_const", 663, 679⟩,
   ⟨"check_add_nowrap", 685, 709⟩,
   ⟨"check_sub_nowrap", 711, 734⟩]

/-- Two additional parsed declarations call helpers beyond the direct group. -/
def payloadSites : List Site :=
  directSites ++ [⟨"tighten_scaled", 641, 657⟩, ⟨"check_mul_nowrap", 736, 758⟩]

/-- Routines operating on local state. -/
def imperativeSites : List Site :=
  [⟨"tighten_ordered_delta", 427, 455⟩, ⟨"tighten_spans", 459, 480⟩,
   ⟨"scaled_floor_u", 483, 493⟩, ⟨"scaled_top_u", 496, 505⟩,
   ⟨"tighten_scaled_unsigned", 509, 534⟩,
   ⟨"tighten_scaled_signed", 542, 569⟩,
   ⟨"tighten_le_scaled_unsigned", 572, 604⟩,
   ⟨"tighten_le_scaled_signed", 607, 638⟩]

/-- The helper in compiler/prove/kernel/propagate.blood, lines 387–405. -/
def productSource := include_str "../bridge/upstream/signed_mul_span.blood"

/-- Widened products in compiler/prove/kernel/propagate.blood. -/
def affine := include_str "../bridge/upstream/affine.blood"

/-- The primitive sign mask agrees with the checked declaration. -/
theorem sign_mask_source : excerpt kernel 368 368 = "priv const I64_BIAS: u64 = 1u64 << 63\n" :=
  by decide +kernel

/-- Parse the actual source for each declaration. -/
def readSite (s : Site) := parse (excerpt kernel s.first s.last)

theorem parsed : (sites.mapM readSite).map (List.map Function.name) =
    some (sites.map Site.name) := by decide +kernel

end Blood.Surface.Tests
