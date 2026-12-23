import Blood.Compiler.Own.Raw.Source.Types

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- Receiver with no explicit operands. -/
def method (recv : Expr) (name : String) : Expr := .call (.field recv name) .nil

/-- One literal operand. -/
def call (fn x : Expr) : Expr := .call fn (.cons x .nil)

/-- OwnPathId specialization of Option. -/
def pathOption : Expr := .specialize "Option" (.named "OwnPathId")

/-- Render each constant with its exact type syntax. -/
def Const.erase {k : Kind} : Const k → Expr
  | .missing => .field (.field (.var "std") "u32") "MAX"
  | .zero => .number "0"
  | .one => .number "1"
  | .one64 => .number "1u64"
  | .no => .var "false"
  | .steps | .ids => .vector .nil
  | .none => .field (.var "Option") "None"
  | .absent => .field pathOption "None"

/-- Exact field reads, free functions, and methods. -/
def Unary.erase {a b : Kind} : Unary a b → Expr → Expr
  | .index, x | .localIndex, x | .tempIndex, x =>
    call (.field (.field (.var "blood") "Ordinal") "index") x
  | .locals, x => .field x "local_roots"
  | .temps, x => .field x "temp_roots"
  | .arena, x => .field x "arena_root"
  | .slotLen, x | .count, x | .length, x => method x "len"
  | .wide, x => method x "to_u64"
  | .narrow, x => method x "to_u32"
  | .ordinal, x => call (.field (.field (.var "blood") "Ordinal") "of") x
  | .someId, x => call (.field (.var "Option") "Some") x
  | .parent, x => call (.field pathOption "Some") x
  | .paths, x => .field x "paths"
  | .edges, x => .field x "children"
  | .steps, x => .field x "steps"
  | .reserve, x => call (.field (.var "Vec") "with_capacity") x
  | .root, x => .field x "root"
  | .element, x => .field x "has_element"
  | .deref, x => .field x "has_deref"
  | .linear, x => .field x "linear_ancestor"
  | .linearEnum, x => .field x "linear_enum_ancestor"

/-- The two-step edge literal has separately typed fields. -/
def Binary.erase {a b c : Kind} : Binary a b c → Expr → Expr → Expr
  | .equal, x, y => .binary .eq x y
  | .lt, x, y => .binary .lt x y
  | .add, x, y => .binary .add x y
  | .get, x, y | .path, x, y => .index x y
  | .lookup, x, y => .call (.var "own_path_root_opt") (.cons x (.cons y .nil))
  | .cloned, x, y => call (.field x "get_cloned") y
  | .pair, x, y => .record (.var "OwnStepKey") (.cons "up" x (.cons "step" y .nil))

/-- Fully qualified CFG root constructor. -/
def tag (name : String) : Expr :=
  .field (.field (.field (.var "blood") "cfg") "Root") name

/-- Preserve each projection tag and each lexical pattern binder. -/
def Pattern.erase {k : Kind} {Δ : List (String × Kind)} : Pattern k Δ → Expr
  | .local => .record (tag "Local") (.cons "local" (.var "local") .nil)
  | .temp => .record (tag "Temp") (.cons "temp" (.var "temp") .nil)
  | .arena => tag "Arena"
  | .element => .field (.field (.var "blood") "PathStep") "Element"
  | .deref => .field (.field (.var "blood") "PathStep") "Deref"
  | .hit => call (.field (.var "Option") "Some") (.var "value")

/-- Common expression vocabulary. -/
abbrev language : Language where
  Kind := Kind
  Call := fun _ _ => Empty
  name := Empty.elim
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Pattern := Pattern
  constant := Const.erase
  unary := Unary.erase
  binary := Binary.erase
  pattern := Pattern.erase

end Blood.Compiler.Own.Raw.Source
