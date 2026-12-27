import Blood.Compiler.Infer.Fresh.Source.Language

namespace Blood.Compiler.Infer.Fresh.Source
open Prove.Source (Environment Ref resolve)
open Occurs (State)
open Prove.Source.Typed.Control (Actions Runtime Output)

/-- Each call returns both mutable parameters, including on error. -/
abbrev Interner (ι : Type) :=
  List Ty → ι → Ty → Option (Except Unsupported TypeId × List Ty × ι)

/-- Every column accepts exactly one element type. -/
inductive Column : Kind → Type where
  /-- Diagnostic origin. -/
  | origins : Column .origin
  /-- Singleton state. -/
  | slots : Column .slot
  /-- Zero initial rank. -/
  | ranks : Column .rank
  /-- Canonical type. -/
  | tys : Column .ty

/-- Vector name on the mutable inference table. -/
def Column.name {k : Kind} : Column k → String
  | .origins => "origins"
  | .slots => "slots"
  | .ranks => "ranks"
  | .tys => "tys"

/-- Perform only the indicated push. The intermediate columns need
not be aligned until the fourth push completes. -/
def Column.push {ι : Type} (s : State) {k : Kind} : Column k → Value ι k → State
  | .origins, o => { s with arena.origins := s.arena.origins ++ [o] }
  | .slots, z => { s with arena.table.rows.slots := s.arena.table.rows.slots ++ [z] }
  | .ranks, r => { s with arena.table.rows.ranks := s.arena.table.rows.ranks ++ [r] }
  | .tys, t => { s with arena.tys := s.arena.tys ++ [t] }

/-- The two projections of the same typed result. -/
inductive Payload : Kind → Kind → Type where
  /-- Propagated diagnostic. -/
  | reason : Payload .outcome .error
  /-- Newly interned ID. -/
  | id : Payload .outcome .ty

/-- An import and a type-indexed family of vector mutations. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Both mutable parameters are resolved independently. -/
  | intern {Γ} (types : Ref "types" Kind.types Γ) (ix : Ref "ix" Kind.index Γ)
      (row : Term Γ .node) : Effect Γ (some .outcome)
  /-- Append to a column at the caller's mutable reference. -/
  | push {Γ k} (d : Ref "inf" Kind.state Γ) (column : Column k) (item : Term Γ k) :
      Effect Γ none

/-- Preserve receiver and argument modes. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Payload
  Op := Effect
  erase := fun
    | .intern _ _ row => .call (.var "sig_type_intern_with")
        (.cons (.byMut (.var "types")) (.cons (.byMut (.var "ix")) (.cons row.erase .nil)))
    | .push _ c x => .call (.field (.field (.var "inf") c.name) "push") (.cons x.erase .nil)

/-- The import cannot write the caller's inference table. -/
def act {ι : Type} (site : Origin → Option Nat) (intern : Interner ι) :
    {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment (Value ι) Γ →
      Option (Output (Value ι) k × Environment (Value ι) Γ)
  | _, _, .intern ns ix row, env => do
    let (answer, after, index) ← intern (ns.get env) (ix.get env) (← row.eval (meaning ι site) env)
    return (answer, ns.set after (ix.set index env))
  | _, _, .push d c x, env => do
    let v ← x.eval (meaning ι site) env
    return ((), d.set (c.push (ι := ι) (d.get env) v) env)

/-- Exactly one payload can be extracted from an interning result. -/
abbrev runtime {ι : Type} (site : Origin → Option Nat) (intern : Interner ι) : Runtime actions where
  toMeaning := meaning ι site
  items := Empty.elim
  payload := fun
    | .reason, .error e => some e
    | .reason, .ok _ => none
    | .id, .error _ => none
    | .id, .ok t => some t
  act := act site intern

end Blood.Compiler.Infer.Fresh.Source
