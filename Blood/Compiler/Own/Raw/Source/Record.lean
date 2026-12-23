import Blood.Compiler.Own.Raw.Source.Lookup

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- Initializers for the individually supplied fields in an OwnPath
record. linear_enum_ancestor can be omitted and defaults to false. -/
structure Record (Γ : language.Scope) where
  /-- Storage object. -/
  root : Term Γ .root
  /-- Path steps. -/
  steps : Term Γ .steps
  /-- Parent. -/
  up : Term Γ .optional
  /-- Cached index flag. -/
  element : Term Γ .bool
  /-- Cached dereference flag. -/
  deref : Term Γ .bool
  /-- Linear ancestor. -/
  linear : Term Γ .bool
  /-- Linear enum ancestor. -/
  linearEnum : Option (Term Γ .bool)
  /-- Initial entry time. -/
  tin : Term Γ .word
  /-- Initial exit time. -/
  tout : Term Γ .word

variable {Γ : language.Scope}

/-- Retain field names and the choice of explicit or default initializer. -/
def Record.erase (p : Record Γ) : Expr :=
  let times := Surface.Fields.cons "tin" p.tin.erase (.cons "tout" p.tout.erase .nil)
  let last := match p.linearEnum with
    | some e => .cons "linear_enum_ancestor" e.erase times
    | none => times
  .record (.var "OwnPath") <|
    .cons "root" p.root.erase <| .cons "steps" p.steps.erase <| .cons "up" p.up.erase <|
    .cons "has_element" p.element.erase <| .cons "has_deref" p.deref.erase <|
    .cons "linear_ancestor" p.linear.erase last

/-- Evaluate every supplied initializer. -/
def Record.eval (p : Record Γ) (lookup : Lookup) (s : Environment Value Γ) : Option Path := do
  let m := meaning lookup
  let obj ← p.root.eval m s
  let steps ← p.steps.eval m s
  let up ← p.up.eval m s
  let elem ← p.element.eval m s
  let deref ← p.deref.eval m s
  let linear ← p.linear.eval m s
  let linearEnum ← (p.linearEnum.getD (.lit .no)).eval m s
  let first ← p.tin.eval m s
  let last ← p.tout.eval m s
  return ⟨obj, steps, up, elem, deref, linear, linearEnum, ⟨first.toNat, last.toNat⟩⟩

/-- The eight tree fields use three distinct forms of initialization.
These types retain the distinction between an empty vector and an
empty map, and the raw arena bit pattern is read as a u32. -/
inductive EmptyVec (α : Type) where
  /-- Empty vector display. -/
  | literal

/-- Render a typed empty vector. -/
def EmptyVec.erase {α : Type} : EmptyVec α → Expr
  | .literal => .vector .nil

/-- Interpret a typed empty vector. -/
def EmptyVec.eval {α : Type} : EmptyVec α → List α
  | .literal => []

/-- Tree initialization, including the exact map type arguments. -/
structure Initializer where
  /-- Path table. -/
  paths : EmptyVec Path
  /-- CFG path translation. -/
  mapping : EmptyVec Id
  /-- Local root ordinals. -/
  locals : EmptyVec UInt32
  /-- Temporary root ordinals. -/
  temps : EmptyVec UInt32
  /-- Single arena slot. -/
  arena : Term [] .word
  /-- Child vectors. -/
  lists : EmptyVec (List Id)
  /-- Root iteration order. -/
  roots : EmptyVec Id

/-- The typed empty map constructor has no operands. -/
def newMap : Expr :=
  .call (.typeArgs (.field (.var "Map") "new") [.named "OwnStepKey", .named "OwnPathId"]) .nil

/-- A free function with no parameters, returning the record literal. -/
def Initializer.erase (i : Initializer) : Surface.Function :=
  ⟨.priv, "own_path_tree_new", [], .named "OwnPathTree", .record (.var "OwnPathTree") <|
    .cons "paths" i.paths.erase <| .cons "cfg_to_own" i.mapping.erase <|
    .cons "local_roots" i.locals.erase <| .cons "temp_roots" i.temps.erase <|
    .cons "arena_root" i.arena.erase <| .cons "children" newMap <|
    .cons "child_lists" i.lists.erase <| .cons "top_roots" i.roots.erase .nil⟩

/-- Build the actual columns. The denotation of Map.new has no hits. -/
def Initializer.run (i : Initializer) : Option State := do
  let arena ← i.arena.eval (meaning unavailable) ()
  return ⟨i.paths.eval, i.mapping.eval, ⟨i.locals.eval, i.temps.eval, arena⟩,
    (fun _ => none), i.lists.eval, i.roots.eval⟩

/-- The initializer in own_path_tree_new. -/
def treeNew : Initializer :=
  ⟨.literal, .literal, .literal, .literal, .lit .missing, .literal, .literal⟩

theorem initialized : treeNew.run = some State.empty := rfl

end Blood.Compiler.Own.Raw.Source
