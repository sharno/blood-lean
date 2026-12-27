import Blood.Compiler.Own.Flow.Program.Types

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)

open Raw.Source (call method tag)

/-- Group the pattern alternatives as in the upstream parser. -/
def reference : Expr :=
  .binary .bitOr (.binary .bitOr (.field (.var "HandleKind") "View")
    (.field (.var "HandleKind") "Mut")) (.field (.var "HandleKind") "Slice")

/-- Exact declaration name of every linked function. -/
def Call.name {Γ : Scope} {k : Kind} : Call Γ k → String
  | .rootOpt => "own_path_root_opt"
  | .isRef => "handle_is_ref"
  | .pathHandle => "path_handle"
  | .behind => "flow_behind_handle"
  | .root => "flow_root"
  | .extend => "flow_extend"
  | .collapseFrom => "flow_collapse_from"
  | .locate => "own_param_path"
  | .via .value => "own_param_path_held"
  | .via .slot => "own_param_slot_held"
  | .held => "sg_param_held"

/-- All syntax used by the parameter helpers. Only a path id can be
extracted by the Some pattern. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .raw .bool
  size := .raw .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Pattern := Pattern
  Call := Call
  name := Call.name
  constant := fun
    | .raw c => c.erase
    | .zero => .number "0"
    | .yes => .var "true"
    | .storage => .field (.var "HandleKind") "Storage"
    | .view => .field (.var "HandleKind") "View"
  unary := fun
    | .raw op, x => op.erase x
    | .exact, x => call (.implicitTag "Exact") x
    | .prefixOnly, x => call (.implicitTag "Prefix") x
    | .tree, x => .field x "tree"
    | .handles, x => .field x "path_handle"
    | .count, x => method x "len"
    | .paths, x => .field x "paths"
    | .children, x => .field x "children"
    | .up, x => .field x "up"
    | .localId, x => call (.field (.field (.var "blood") "Ordinal") "of") x
    | .localRoot, x => .record (tag "Local") (.cons "local" x .nil)
    | .clone, x => method x "clone"
  binary := fun
    | .raw op, x, y => op.erase x y
    | .step, x, y | .handle, x, y => .index x y
    | .lookup, x, y => call (.field x "lookup") y
    | .same, x, y => .binary .eq x y
    | .make which, x, y => Signature.Sources.Program.language.binary (.make which) x y
  pattern := fun
    | .path => .binary .bitOr (call (.implicitTag "Exact") (.var "p"))
        (call (.implicitTag "Prefix") (.var "p"))
    | .reference => reference
    | .view => .field (.field (.var "blood") "LoanKind") "View"
    | .element => .implicitTag "Element"
    | .present .reference => call (.field (.var "Option") "Some") (.var "value")
    | .present .view => call (.implicitTag "Some") (.var "value")

/-- The flow helpers mutate locals, without external mutable calls. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Optional
  Op := fun _ _ => Empty
  erase := Empty.elim

/-- A typed expression at the current scope. -/
abbrev Term := Prove.Source.Typed.Term language

/-- One statement in a value-returning procedure. -/
abbrev Body (Γ : Scope) (k : Kind) := Stmt actions (some k) Γ

/-- An executable query. -/
abbrev Query (Γ : Scope) (k : Kind) := Routine actions Γ (some k)

/-- A resolved slot must have the expected type even if shadowed. -/
def ref {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (resolve name k Γ).get ok

/-- A read shares the assignment resolution rule. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var (ref name ok)

end Blood.Compiler.Own.Flow.Program
