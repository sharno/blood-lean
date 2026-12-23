import Blood.Compiler.Infer.Union.Language

namespace Blood.Compiler.Infer.Rule
open Blood.Surface (Expr)
open Prove.Source (Ref resolve)
open Prove.Source.Typed (Language)

/-- An ignored record payload. -/
def anyFields (owner tag : String) : Expr :=
  .record (.field (.var owner) tag) .rest

/-- A shorthand option payload. -/
def someOf (x : Expr) : Expr := .call (.implicitTag "Some") (.cons x .nil)

/-- Strict erasure to the actual record and tag patterns, including
wildcards and ignored fields. -/
def pattern {k : Kind} {Γ : Scope} : Pattern k Γ → Expr
  | .left => .pair (.field (.var "InferKind") "General") (.var "k")
  | .right => .pair (.var "k") (.field (.var "InferKind") "General")
  | .ints => .pair (.record (.field (.var "InferKind") "IntLit")
      (.cons "high" (.var "high") (.cons "low" (.var "low") .nil))) (anyFields "InferKind" "IntLit")
  | .floats => .pair (.record (.field (.var "InferKind") "FloatLit")
      (.cons "bits" (.var "bits") .nil)) (anyFields "InferKind" "FloatLit")
  | .mixed => .binary .bitOr
      (.pair (anyFields "InferKind" "IntLit") (anyFields "InferKind" "FloatLit"))
      (.pair (anyFields "InferKind" "FloatLit") (anyFields "InferKind" "IntLit"))
  | .parent => .record (.field (.var "InferState") "Unbound") <|
      .cons "site" (.var "site") <| .cons "origin" (.var "origin") <| .cons "kind" (.var "pk") .nil
  | .child => .record (.field (.var "InferState") "Unbound") (.cons "kind" (.var "ck") .rest)
  | .other => .binary .bitOr (anyFields "InferState" "Link") (anyFields "InferState" "Bound")
  | .hasSlot => someOf (.var "_")
  | .slot => someOf (.var "slot")

/-- Type-indexed spelling of constructor and operation names. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Pattern := Pattern
  pattern := pattern
  Call := Call
  name := fun
    | .join => "infer_join_kind"
    | .int => "IntLit"
    | .float => "FloatLit"
    | .undo => "InferUndo"
    | .unbound => "Unbound"
    | .mismatch => "Mismatch"
  recordHead := fun
    | .join => none
    | .int => some (.field (.var "InferKind") "IntLit")
    | .float => some (.field (.var "InferKind") "FloatLit")
    | .undo => some (.var "InferUndo")
    | .unbound => some (.field (.var "InferState") "Unbound")
    | .mismatch => some (.field (.var "UnifyErr") "Mismatch")
  constant := fun
    | .zero => .number "0"
    | .one => .number "1"
    | .absent => .implicitTag "None"
  unary := fun
    | .index, x => .call (.field (.field (.var "blood") "Ordinal") "index") (.cons x .nil)
    | .ofIndex, x => .call (.field (.field (.var "blood") "Ordinal") "of") (.cons x .nil)
    | .slots, x => .field x "slots"
    | .ranks, x => .field x "ranks"
    | .tys, x => .field x "tys"
    | .marks, x => .field x "marks"
    | .len, x => .call (.field x "len") .nil
    | .present, x => someOf x
    | .link, x => .record (.field (.var "InferState") "Link") (.cons "parent" x .nil)
  binary := fun
    | .get, x, y => .index x y
    | .lower, x, y | .lt, x, y => .binary .lt x y
    | .tie, x, y | .same, x, y | .equal, x, y => .binary .eq x y
    | .ne, x, y => .binary .ne x y
    | .ge, x, y => .binary .ge x y
    | .pair, x, y => .pair x y

/-- Local terms use the same vocabulary as the statement evaluator. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Bind a read only at a name known to resolve to the requested type. -/
def read {Γ : Scope} {k : Kind} (n : String)
    (ok : (resolve n k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve n k Γ).get ok)

/-- All mutations name the in-scope inference parameter. -/
def dest {Γ : Scope} (ok : (resolve "inf" Kind.arena Γ).isSome = true := by rfl) :
    Ref "inf" Kind.arena Γ :=
  (resolve "inf" Kind.arena Γ).get ok

end Blood.Compiler.Infer.Rule
