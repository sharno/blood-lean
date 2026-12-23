import Blood.Compiler.Signature.Code.Bounds

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

/-- Compare full vectors by scanning the shorter one, then breaking
ties by length. -/
def stepsCmp : Routine (pair .steps) .order :=
  ⟨.priv, Call.stepsCmp.name,
    .bind "n" .infer (limit (.one .len (read "a")) (.one .len (read "b"))) <|
    .bind "o" .infer (.call .compareN
      (.cons (read "a") (.cons (read "b") (.cons (read "n") .nil)))) <|
    .value (.casesOf (read "o") <|
      .cons (.order .eq) (.two .compareSize (.one .len (read "a")) (.one .len (read "b"))) <|
      .cons .rest (read "o") .nil)⟩

/-- Test the length first, permitting the imported scan to be skipped. -/
def prefixEq : Routine (bounded "n") .bool :=
  ⟨.priv, Call.prefixEq.name,
    .value (.both (.two .eq (.one .len (read "a")) (read "n"))
      (.call .starts (.cons (read "a") (.cons (read "b") .nil))))⟩

/-- Return the tie test for Equal and the two booleans for Less and Greater. -/
def resolveOrder {Γ : Scope} (x : Term Γ .order) (tie : Term Γ .bool) : Term Γ .bool :=
  .casesOf x <|
    .cons (.order .lt) (.lit (.flag true)) <|
    .cons (.order .gt) (.lit (.flag false)) <|
    .cons (.order .eq) tie .nil

/-- Strict comparison with a read-only prefix key. -/
def prefixBefore : Routine (bounded "plen") .bool :=
  ⟨.priv, Call.prefixBefore.name,
    .bind "n" .infer (limit (.one .len (read "a")) (read "plen")) <|
    .value (resolveOrder (.call .compareN
      (.cons (read "a") (.cons (read "b") (.cons (read "n") .nil))))
      (.two .lt (.one .len (read "a")) (read "plen")))⟩

/-- Same-input comparison inside sg_path_before. -/
def earlier : Term (("n", .size) :: pair .path) .bool :=
  resolveOrder (.call .compareN (.cons (.one .steps (read "a"))
    (.cons (.one .steps (read "b")) (.cons (read "n") .nil))))
    (.two .lt (.one .len (.one .steps (read "a"))) (.one .len (.one .steps (read "b"))))

/-- Full strict comparison, using the input ordinal first. -/
def before : Routine (pair .path) .bool :=
  ⟨.priv, Call.before.name,
    .early (.two .other (.one .input (read "a")) (.one .input (read "b")))
      (.two .earlier (.one .input (read "a")) (.one .input (read "b"))) <|
    .bind "n" .infer (limit (.one .len (.one .steps (read "a")))
      (.one .len (.one .steps (read "b")))) (.value earlier)⟩

/-- Three-way comparator passed to sort_unstable_by. -/
def pathCmp : Routine (pair .path) .order :=
  ⟨.priv, Call.pathCmp.name,
    .early (.two .other (.one .input (read "a")) (.one .input (read "b")))
      (.two .cmp (.one .input (read "a")) (.one .input (read "b"))) <|
    .value (.call .stepsCmp
      (.cons (.one .steps (read "a")) (.cons (.one .steps (read "b")) .nil)))⟩

/-- Full equality also short-circuits on the input number. -/
def pathEq : Routine (pair .path) .bool :=
  ⟨.priv, Call.pathEq.name,
    .value (.both (.two .same (.one .input (read "a")) (.one .input (read "b")))
      (.call .stepsEq (.cons (.one .steps (read "a")) (.cons (.one .steps (read "b")) .nil))))⟩

end Blood.Compiler.Signature.Code
