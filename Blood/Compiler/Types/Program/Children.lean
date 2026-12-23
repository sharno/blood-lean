import Blood.Compiler.Types.Program.Child

namespace Blood.Compiler.Types.Program
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Actions Runtime Routine Stmt Output)

/-- Only the growing list of child IDs is mutable. -/
inductive Action : Scope → Option Kind → Type where
  /-- The destination must be a vector of type IDs in this scope. -/
  | push {Γ name} (dest : Ref name Kind.ids Γ) (x : Term Γ .tid) : Action Γ none

/-- `push` takes the stored value of the child, not its index. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Action
  erase := fun
    | @Action.push _ name _ x => .call (.field (.var name) "push") (.cons x.erase .nil)

/-- Update the destination in place, represented by a new environment. -/
def act (lib : Imports) {Γ k} : Action Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | .push dest x, env => do
    let v ← x.eval (meaning lib) env
    return ((), dest.set (dest.get env ++ [v]) env)

/-- Give the local child vector ordinary list semantics. -/
abbrev runtime (lib : Imports) : Runtime actions where
  toMeaning := meaning lib
  items := Empty.elim
  payload := Empty.elim
  act := act lib

/-- The vector preexists the loop and determines the next index. -/
abbrev collecting : Scope := ("children", .ids) :: nodeArgs

/-- Loop until child access yields no further value. -/
def collectLoop : Stmt actions (some .ids) collecting :=
  .whileMatch (.call .child (.cons (read "n") (.cons (.one .count (read "children")) .nil)))
    .present (.act (.push (ref "children") (read "child")))

/-- `Named` and `Tuple` use the stored vector directly. -/
def children : Routine actions nodeArgs (some .ids) where
  visibility := .pub
  name := Call.children.name
  body := .earlyLet rfl (read "n") (.node (.args "args" .done))
    (.one (.clone .ids) (read "args")) <|
    .earlyLet rfl (read "n") (.node (.items "items"))
      (.one (.clone .ids) (read "items")) <|
    .bind "children" .explicit (.lit .empty) <|
    .seq collectLoop (.result rfl (read "children"))

end Blood.Compiler.Types.Program
