import Blood.Compiler.Signature.Vector.Sort

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- Primitive mutations and calls. A move is explicit at the use
site. A replacement returns the old value as a new move-only local. -/
inductive Op (Γ : Scope) : Option Kind → Type where
  /-- Sort by the module's path comparator. -/
  | sort (dst : Slot Γ .paths) : Op Γ none
  /-- Remove an index and report whether it was present. -/
  | pop (stack : Slot Γ .indices) : Op Γ (some .bool)
  /-- Append a new candidate to the stack. -/
  | pushIndex (stack : Slot Γ .indices) (i : Code.Term Γ .size) : Op Γ none
  /-- Leave the dummy record in the source and obtain its old contents. -/
  | openSlot (src : Slot Γ .paths) (i : Code.Term Γ .size) : Op Γ (some .transfer)
  /-- Write an element, consuming the supplied value. -/
  | replace (dst : Slot Γ .paths) (i : Code.Term Γ .size) (value : Supply Γ) :
      Op Γ (some .transfer)
  /-- Append one path. -/
  | push (dst : Slot Γ .paths) (value : Supply Γ) : Op Γ none
  /-- Discard a suffix. -/
  | truncate (dst : Slot Γ .paths) (n : Code.Term Γ .size) : Op Γ none
  /-- Direct checked standard-library insert with a failure assertion. -/
  | insert (dst : Slot Γ .paths) (pos : Code.Term Γ .size) (value : Slot Γ .transfer) : Op Γ none
  /-- Call the compiler's wrapper with an owned clone. -/
  | insertAt (dst : Slot Γ .paths) (pos : Code.Term Γ .size) (p : Code.Term Γ .path) : Op Γ none
  /-- Select a mode at the call to sg_note_in. -/
  | note (dst : Slot Γ .paths) (p : Code.Term Γ .path) (through : Bool) : Op Γ none

variable {Γ : Scope} {k : Kind}

private def methodCall (s : Slot Γ k) (name : String) (args : Surface.Args) : Expr :=
  .call (.field (.var s.name) name) args

/-- Recover exact calls, including the library qualifier and argument modes. -/
def Op.erase : {result : Option Kind} → Op Γ result → Expr
  | _, .sort dst => methodCall dst "sort_unstable_by" (.cons (.var Call.pathCmp.name) .nil)
  | _, .pop stack => methodCall stack "pop" .nil
  | _, .pushIndex stack i => methodCall stack "push" (.cons i.erase .nil)
  | _, .openSlot src i => replaceCall src i vacantSyntax
  | _, .replace dst i value => replaceCall dst i value.erase
  | _, .push dst value => methodCall dst "push" (.cons value.erase .nil)
  | _, .truncate dst n => methodCall dst "truncate" (.cons n.erase .nil)
  | _, .insert dst pos value =>
    .orAssert (.call (.typeArgs (.field (.field (.var "std") "Vec") "insert") [Code.spell .path])
      (.cons (.byMut (.var dst.name)) (.cons pos.erase (.cons (.byMove (.var value.name)) .nil))))
      (.var "false")
  | _, .insertAt dst pos p =>
    .call (.var "sg_path_insert_at") (.cons (.byMut (.var dst.name))
      (.cons pos.erase (.cons (Supply.clone p).erase .nil)))
  | _, .note dst p through =>
    .call (.var "sg_note_in") (.cons (.byMut (.var dst.name))
      (.cons p.erase (.cons (.var (if through then "true" else "false")) .nil)))

/-- Interface to the two mutable routines called from this file. -/
structure Imports where
  /-- In-place insertion with an explicit position and an owned argument. -/
  insert : List ParamPath → Nat → ParamPath → Option (List ParamPath) := fun _ _ _ => none
  /-- Merge a single path, selected by mode. -/
  note : List ParamPath → ParamPath → Bool → Option (List ParamPath) := fun _ _ _ => none

/-- Typed statement effects. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Op
  erase := Op.erase

/-- A vector mutation statement. -/
abbrev Cmd := Stmt actions none

/-- A top-level vector procedure. -/
abbrev Proc (args : Scope) := Prove.Source.Typed.Control.Routine actions args none

end Blood.Compiler.Signature.Vector
