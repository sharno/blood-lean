import Blood.Prove.Blocks.Term

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

open Surface (Expr Args)

/-- The source identifier always comes from the lexical reference
used by execution. -/
def variableExpr {Γ : Context} {n : String} {t : Ty} (_slot : Ref n t Γ) : Expr :=
  .var n

/-- A method call preserves the receiver separately from the arguments. -/
def method (recv : Expr) (name : String) (args : List Expr := []) : Expr :=
  .call (.field recv name) (args.foldr Args.cons .nil)

/-- Erasure is structural. It neither evaluates the term nor inspects
the source against which the result will be checked. -/
def Term.erase {Γ : Context} {t : Ty} : Term Γ t → Expr
  | .var ref => variableExpr ref
  | .num n => .number (toString n.val)
  | .no => .var "false"
  | .test op x y => .binary op.op x.erase y.erase
  | .le x y => .binary .le x.erase y.erase
  | .ne x y => .binary .ne x.erase y.erase
  | .cmp x y => method x.erase "cmp" [y.erase]
  | .both x y => .binary .and x.erase y.erase
  | .negate x => .unary .not x.erase
  | .whenSome name x check =>
    let pat := Expr.call (.implicitTag "Some") (.cons (.var name) .nil)
    .binary .and (.isTag x.erase pat) check.erase
  | .add x y => .binary .add x.erase y.erase
  | .sub x y => .binary .sub x.erase y.erase
  | .widen x => method x.erase "to_u64"
  | .get xs i => method xs.erase "get" [i.erase]
  | .index xs i => .index xs.erase i.erase
  | .len xs => method xs.erase "len"
  | .copy xs => method xs.erase "clone"
  | .pair x y => .vector (.cons x.erase (.cons y.erase .nil))
  | .record x y =>
    .record (.var "RankedBlock") (.cons "rank" x.erase (.cons "block" y.erase .nil))
  | .rank x => .field x.erase "rank"
  | .block x => .field x.erase "block"
  | .decorate name xs y => .comprehension name xs.erase y.erase
  | .unpack name xs y => .comprehension name xs.erase y.erase
  | .choose c a b => .branch c.erase a.erase b.erase
  | .list sc f => .field sc.erase f.name
  | .mark sc i => method (.field sc.erase "dom_stamp") "get" [i.erase]

end Blood.Prove.Blocks
