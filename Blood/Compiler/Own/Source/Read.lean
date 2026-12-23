import Blood.Compiler.Own.Source.Query

namespace Blood.Compiler.Own.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning)
open Blood.Surface (Expr Ty)
open Overlap (Key aliases)

/-- Both routines have the same signature. -/
abbrev inputs : language.Scope := [("tree", .tree), ("a", .pathId), ("b", .pathId)]

/-- Both bodies start with the same two local declarations. -/
abbrev locals : language.Scope := ("ib", .size) :: ("ia", .size) :: inputs

/-- Expressions in the query vocabulary. -/
abbrev Term := Prove.Source.Typed.Term language

/-- A complete declaration. -/
abbrev Query := Prove.Source.Typed.Function language inputs .bool

/-- A variable checked against the lexical environment by name and type. -/
def read {Γ : language.Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by decide) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

/-- tree.paths[ia] -/
def lhs : Term locals .row := .two .get (.one .paths (read "tree")) (read "ia")

/-- tree.paths[ib] -/
def rhs : Term locals .row := .two .get (.one .paths (read "tree")) (read "ib")

/-- Short circuit before reading either exit time. -/
def test (x y : Term locals .row) : Term locals .bool :=
  .both (.two .le (.one .tin x) (.one .tin y)) (.two .le (.one .tout y) (.one .tout x))

/-- Preserve each local's name, initialization order and inferred type. -/
def query (name : String) (body : Prove.Source.Typed.Block language .bool locals .function) :
    Query :=
  ⟨.priv, name, .bind "ia" .infer (.one .index (read "a")) <|
    .bind "ib" .infer (.one .index (read "b")) body⟩

/-- Whole declaration of own_path_covers. -/
def covers : Query := query "own_path_covers" (.value (test lhs rhs))

/-- Whole declaration of own_path_overlaps. -/
def overlaps : Query :=
  query "own_path_overlaps" <|
    .early (.two .ne (.one .root lhs) (.one .root rhs)) (.lit (.truth false)) <|
    .early (test lhs rhs) (.lit (.truth true)) <|
    .early (test rhs lhs) (.lit (.truth true)) <|
    .value (.two .alias (.one .steps lhs) (.one .steps rhs))

private theorem short (p : Prop) [Decidable p] (v : Bool) :
    (if p then some v else some (decide p)) = some (decide p && v) := by
  by_cases h : p <;> simp [h]

variable {a b : Id} {rows : List Row} {x y : Row}

/-- Neither valid lookup can fail. The imported classifier is not needed. -/
theorem covers_run (check : Alias) (left : rows[a.index]? = some x)
    (right : rows[b.index]? = some y) :
    covers.body.run (meaning check) (rows, a, b, ()) =
      some (decide (x.stamp.Contains y.stamp)) := by
  simp [covers, query, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    test, lhs, rhs, meaning, read, resolve, Ref.get, left, right, Stamp.Contains, short]

/-- The fallback is a dependency only if neither shortcut fires. -/
theorem overlaps_run {check : Alias} (linked : ∀ xs ys, check xs ys = some (aliases xs ys))
    (left : rows[a.index]? = some x) (right : rows[b.index]? = some y) :
    overlaps.body.run (meaning check) (rows, a, b, ()) = some (x.overlaps y) := by
  simp [overlaps, query, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    test, lhs, rhs, meaning, read, resolve, Ref.get, left, right, linked,
    Row.overlaps, Stamp.Contains, short, Prove.Source.Typed.Context.leave]
  grind

end Blood.Compiler.Own.Source
