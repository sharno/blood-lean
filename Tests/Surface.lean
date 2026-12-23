import Blood.Surface.Parse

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

/-- A selected function and the exact line range of its definition. -/
structure Site where
  /-- Expected name in the source. -/
  name : String
  /-- First line. -/
  first : Nat
  /-- Last line. -/
  last : Nat

/-- Selected numeric kernel declarations in source order. -/
def sites : List Site :=
  [⟨"cmp_flip", 72, 78⟩, ⟨"signed_max", 84, 84⟩,
   ⟨"signed_min", 85, 85⟩, ⟨"unsigned_max", 86, 86⟩,
   ⟨"sat_add_u", 87, 87⟩, ⟨"sat_sub_u", 88, 88⟩,
   ⟨"uspan_meet", 107, 111⟩, ⟨"uspan_join", 114, 116⟩,
   ⟨"uspan_cmp_bound", 120, 133⟩, ⟨"uspan_arith", 138, 161⟩,
   ⟨"uspan_div_rem", 166, 186⟩, ⟨"sat_add_i", 187, 187⟩,
   ⟨"sub_wraps", 188, 188⟩, ⟨"add_i64", 189, 189⟩,
   ⟨"sub_i64", 190, 190⟩, ⟨"mul_i64", 193, 201⟩,
   ⟨"floor_div_pos", 204, 209⟩, ⟨"ceil_div_pos", 212, 217⟩,
   ⟨"is_pow2_i64", 220, 224⟩, ⟨"shift_u", 234, 238⟩,
   ⟨"shift_i", 240, 243⟩, ⟨"edge_weight", 377, 383⟩]

/-- Declarations with field bindings, guards, payloads or tag tests. -/
def directSites : List Site :=
  [⟨"same_int_family", 226, 232⟩,
   ⟨"shift_span", 246, 252⟩,
   ⟨"move_wraps", 255, 271⟩,
   ⟨"shift_span_exact", 274, 277⟩,
   ⟨"scale_span_exact", 280, 299⟩,
   ⟨"span_point", 302, 308⟩,
   ⟨"reflect_span", 311, 325⟩,
   ⟨"join_span", 335, 345⟩,
   ⟨"tighten_ne_const", 653, 669⟩,
   ⟨"check_add_nowrap", 675, 699⟩,
   ⟨"check_sub_nowrap", 701, 724⟩]

/-- Two additional parsed declarations call helpers beyond the direct group. -/
def payloadSites : List Site :=
  directSites ++ [⟨"tighten_scaled", 631, 647⟩, ⟨"check_mul_nowrap", 726, 748⟩]

/-- Routines operating on local state. -/
def imperativeSites : List Site :=
  [⟨"tighten_spans", 395, 475⟩,
   ⟨"tighten_scaled_unsigned", 479, 518⟩,
   ⟨"tighten_scaled_signed", 526, 555⟩,
   ⟨"tighten_le_scaled_unsigned", 558, 599⟩,
   ⟨"tighten_le_scaled_signed", 602, 628⟩]

/-- The helper in compiler/prove/kernel/propagate.blood, lines 382–400. -/
def productSource := include_str "../bridge/upstream/signed_mul_span.blood"

/-- Parse the actual source for each declaration. -/
def Site.read (s : Site) := parse (excerpt kernel s.first s.last)

theorem parsed : (sites.mapM Site.read).map (List.map Function.name) =
    some (sites.map Site.name) := by decide +kernel

end Blood.Surface.Tests
