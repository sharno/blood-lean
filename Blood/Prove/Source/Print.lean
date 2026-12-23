import Blood.Prove.Source.Program

/-! Pretty-printer for the forms appearing in witness.blood.
Grouping is explicit in the tree. The proof checks one fixed set of
well-grouped bodies. This is not a general parser round-trip theorem. -/
namespace Blood.Prove.Source
open Witness

/-- Source spelling of a type. -/
def Ty.render : Ty → String
  | .bool => "bool"
  | .u32 => "u32"
  | .u64 => "u64"
  | .i64 => "i64"
  | .edge => "DiffEdge"
  | .edges => "Vec<DiffEdge>"
  | .indices => "Vec<u32>"
  | .checked => "Option<i64>"
  | .verdict => "WitnessVerdict"

/-- Constructor names for the Blood error enumeration. -/
def errorName : Error → String
  | .edgeOutOfRange => "EdgeOutOfRange"
  | .nodeOutOfRange => "NodeOutOfRange"
  | .brokenChain => "BrokenChain"
  | .weightOverflow => "WeightOverflow"
  | .wrongDest => "WrongDest"
  | .boundExceeded => "BoundExceeded"
  | .emptyBoundExceeded => "EmptyBoundExceeded"
  | .cycleNotNegative => "CycleNotNegative"
  | .cycleEmpty => "CycleEmpty"
  | .cycleNotClosed => "CycleNotClosed"

/-- The operand types disambiguate comparison overloads. -/
def Test.render {t : Ty} : Test t → String
  | .same | .equal => " == "
  | .differs | .different => " != "
  | .above | .greater => " > "
  | .ge | .atLeast => " >= "

private def field (key value : String) :=
  if key = value then key else key ++ ": " ++ value

private def reject (err : Error) (offset : String) : String :=
  "WitnessVerdict.Reject { err: WitnessErr." ++ errorName err ++ ", " ++ field "at" offset ++ " }"

private def valid (total steps : String) : String :=
  "WitnessVerdict.Valid { " ++ field "sum" total ++ ", " ++ field "steps" steps ++ " }"

/-- Emit an expression with its grouping, variable names and field puns. -/
def Expr.render {Γ : Context} {t : Ty} : Expr Γ t → String
  | .read (n := n) _ => n
  | .zero => "0u64"
  | .nilCost => "0i64"
  | .minusOne => "-1i64"
  | .max => "std.u64.MAX"
  | .widen x => x.render ++ ".to_u64()"
  | .count xs | .length xs => xs.render ++ ".len()"
  | .edge xs i | .index xs i => xs.render ++ ".items.get(" ++ i.render ++ ")"
  | .left e => e.render ++ ".a"
  | .right e => e.render ++ ".b"
  | .cost e => e.render ++ ".c"
  | .wrap x y => x.render ++ ".wrapping_add(" ++ y.render ++ ")"
  | .absent => "Option<i64>.None"
  | .present s => "Option<i64>.Some(" ++ s.render ++ ")"
  | .test op x y => x.render ++ op.render ++ y.render
  | .both x y => x.render ++ " && " ++ y.render
  | .either x y => x.render ++ " || " ++ y.render
  | .group e => "(" ++ e.render ++ ")"
  | .valid s k => Source.valid s.render k.render
  | .reject err i => Source.reject err i.render
  | .success v => v.render ++ " is WitnessVerdict.Valid { .. }"
  | .add x y => "witness_add_i64(" ++ x.render ++ ", " ++ y.render ++ ")"
  | .scoped es a n x y w ids =>
    "replay_diff_witness_scoped(" ++ String.intercalate ", "
      [es.render, a.render, n.render, x.render, y.render, w.render, ids.render] ++ ")"

private def indent (d : Nat) := String.ofList (List.replicate (4*d) ' ')

private def line (d : Nat) (s : String) := indent d ++ s ++ "\n"

private def annotation (t : Ty) : Binding → String
  | .inferred => ""
  | .annotated => ": " ++ t.render

/-- Emit a block in the upstream file's layout. -/
def Block.render {Γ : Context} {r : Ty} (d : Nat) : Block r Γ → String
  | .next => ""
  | .value e => line d e.render
  | .exit e => line d ("return " ++ e.render)
  | .letVar (t := t) style n e rest =>
    line d ("let " ++ n ++ annotation t style ++ " = " ++ e.render) ++ rest.render d
  | .someElse n x fail rest =>
    line d ("let .Some(" ++ n ++ ") = " ++ x.render ++ " else {") ++
    line (d+1) ("return " ++ fail.render) ++ line d "}" ++ rest.render d
  | .assign (n := n) _ x rest => line d (n ++ " = " ++ x.render) ++ rest.render d
  | .when cond body rest =>
    line d ("if " ++ cond.render ++ " {") ++ body.render (d+1) ++ line d "}" ++ rest.render d
  | .branch cond yes no =>
    line d ("if " ++ cond.render ++ " {") ++ yes.render (d+1) ++
    line d "} else {" ++ no.render (d+1) ++ line d "}"
  | .range n bound body rest =>
    line d ("for " ++ n ++ " in 0u64.." ++ bound.render ++ " {") ++
    body.render (d+1) ++ line d "}" ++ rest.render d
  | .inspect v ok err₁ first err₂ second other =>
    line d ("match " ++ v.render ++ " {") ++
    line (d+1) (valid "sum" "steps" ++ " => " ++ ok.render) ++
    line (d+1) (reject err₁ "at" ++ " => " ++ first.render) ++
    line (d+1) (reject err₂ "at" ++ " => " ++ second.render) ++
    line (d+1) ("other => " ++ other.render) ++ line d "}"

/-- The four declarations in source order. -/
inductive Function where
  /-- Local signed arithmetic helper. -/
  | add
  /-- Scoped witness replay. -/
  | path
  /-- Boolean facade. -/
  | check
  /-- Negative-cycle replay. -/
  | cycle

private def Function.header : Function → String
  | .add => "@inline\npriv fn witness_add_i64"
  | .path => "@inline\npub fn replay_diff_witness_scoped"
  | .check => "priv fn replay_diff_witness"
  | .cycle => "pub fn replay_neg_cycle_i64"

private def parameters (f : Function) (ctx : Context) : String :=
  let args := ctx.map fun (n, t) => n ++ ": " ++ t.render
  match f with
  | .add => String.intercalate ", " args
  | .path | .check | .cycle => "\n" ++ String.join (args.map (fun x => line 1 (x ++ ",")))

private def definition {Γ : Context} {t : Ty} (f : Function) (b : Block t Γ) : String :=
  f.header ++ "(" ++ parameters f Γ ++ ") -> " ++ t.render ++ " {\n" ++ b.render 1 ++ "}\n"

/-- Signature types and parameter names come from the body indices. -/
def Function.render (f : Function) : String :=
  match f with
  | .add => definition f addBody
  | .path => definition f pathBody
  | .check => definition f checkBody
  | .cycle => definition f cycleBody

end Blood.Prove.Source
