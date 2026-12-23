import Blood.Compiler.Own.Raw.Source.Record

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

/-- One of the two root vectors. -/
inductive Column where
  /-- local_roots -/
  | locals
  /-- temp_roots -/
  | temps

/-- A reference resolves to the exclusive parameter in this scope. -/
abbrev TreeRef (Γ : language.Scope) := Ref "tree" Kind.mutTree Γ

/-- Effects in the root and child insertion bodies. A root match
extends the two indexed cases with distinct ordinal types. -/
inductive Effect : language.Scope → Type where
  /-- Sequential effects. -/
  | seq {Γ} (first next : Effect Γ) : Effect Γ
  /-- A let-bound sub-block with effects on outer variables. -/
  | bind {Γ k} (name : String) (value : Term Γ k)
      (tail : Effect ((name, k) :: Γ)) : Effect Γ
  /-- Exhaustive branch on the CFG root. -/
  | byRoot {Γ} (value : Term Γ .root)
      (onLocal : Effect (("local", .localId) :: Γ))
      (onTemp : Effect (("temp", .tempId) :: Γ))
      (onArena : Effect Γ) : Effect Γ
  /-- Extend one ordinal vector on demand. -/
  | grow {Γ} (dst : TreeRef Γ) (column : Column) (need : Term Γ .size)
      (fill : Term Γ .word) : Effect Γ
  /-- Indexed assignment to a previously allocated slot. -/
  | slot {Γ} (dst : TreeRef Γ) (column : Column) (i : Term Γ .size)
      (raw : Term Γ .word) : Effect Γ
  /-- Assignment to the arena field. -/
  | arena {Γ} (dst : TreeRef Γ) (raw : Term Γ .word) : Effect Γ
  /-- Append a fully initialized path. -/
  | pushPath {Γ} (dst : TreeRef Γ) (value : Record Γ) : Effect Γ
  /-- Append a vector of children. -/
  | pushList {Γ} (dst : TreeRef Γ) (xs : Term Γ .ids) : Effect Γ
  /-- Append the id to the root order. -/
  | pushRoot {Γ} (dst : TreeRef Γ) (i : Term Γ .pathId) : Effect Γ
  /-- Map insert. -/
  | insert {Γ} (dst : TreeRef Γ) (key : Term Γ .edge) (id : Term Γ .pathId) : Effect Γ
  /-- Push a child id at one parent index. -/
  | pushChild {Γ} (dst : TreeRef Γ) (i : Term Γ .size) (id : Term Γ .pathId) : Effect Γ
  /-- Copy from a parent vector onto the end of a local one. -/
  | append {Γ name} (dst : Ref name Kind.steps Γ) (xs : Term Γ .steps) : Effect Γ
  /-- Push one projection onto a local vector. -/
  | push {Γ name} (dst : Ref name Kind.steps Γ) (x : Term Γ .step) : Effect Γ

/-- A function body always returns an OwnPathId. -/
inductive Body : language.Scope → Type where
  /-- Return a path id at the end. -/
  | result {Γ} (value : Term Γ .pathId) : Body Γ
  /-- Return immediately on a successful option lookup. -/
  | hit {Γ} (lookup : Term Γ .optional)
      (yes : Term (("value", .pathId) :: Γ) .pathId) (no : Body Γ) : Body Γ
  /-- Local binding in scope throughout the remaining body. -/
  | bind {Γ k} (name : String) (note : Annotation) (value : Term Γ k)
      (tail : Body ((name, k) :: Γ)) : Body Γ
  /-- Fall through only on successful mutation. -/
  | act {Γ} (change : Effect Γ) (tail : Body Γ) : Body Γ

/-- Projection from the actual exclusive parameter. -/
def member (name : String) := Expr.field (.var "tree") name

/-- Select the sparse vector. -/
def Column.erase : Column → Expr
  | .locals => member "local_roots"
  | .temps => member "temp_roots"

/-- Compound statements retain every left-hand side. -/
def Effect.erase {Γ : language.Scope} : Effect Γ → Expr
  | .seq first next => .sequence first.erase next.erase
  | .bind name init tail => .bind name none init.erase tail.erase
  | .byRoot x l t a => .casesOf x.erase <|
    .cons Pattern.local.erase l.erase <| .cons Pattern.temp.erase t.erase <|
    .cons Pattern.arena.erase a.erase .nil
  | .grow _ column need fill => .call (.field (.var "compiler") "grow_to")
    (.cons (.byMut column.erase) (.cons need.erase (.cons fill.erase .nil)))
  | .slot _ col i x => .store (.index col.erase i.erase) x.erase
  | .arena _ x => .store (member "arena_root") x.erase
  | .pushPath _ p => call (.field (member "paths") "push") p.erase
  | .pushList _ xs => call (.field (member "child_lists") "push") xs.erase
  | .pushRoot _ i => call (.field (member "top_roots") "push") i.erase
  | .insert _ k i => .call (.field (member "children") "insert") (.cons k.erase (.cons i.erase .nil))
  | .pushChild _ i id => call (.field (.index (member "child_lists") i.erase) "push") id.erase
  | @append _ n _ xs => call (.field (.var n) "append_copy") xs.erase
  | @push _ n _ x => call (.field (.var n) "push") x.erase

/-- Rebuild the expression tree without any interpretation. -/
def Body.erase {Γ : language.Scope} : Body Γ → Expr
  | .result x => x.erase
  | .hit test x tail => .early (.isTag test.erase Pattern.hit.erase) x.erase tail.erase
  | @bind _ k name note init tail => .bind name (note.apply (spell k)) init.erase tail.erase
  | .act change tail => .sequence change.erase tail.erase

end Blood.Compiler.Own.Raw.Source
