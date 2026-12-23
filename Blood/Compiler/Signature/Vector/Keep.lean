import Blood.Compiler.Signature.Vector.Job

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (unbind thenDo)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}

/-- The gap between w and r moves forward by one on a retained path.
Its contents have no bearing on subsequent comparisons. -/
def shifted : List ParamPath → List ParamPath
  | [] => []
  | _ :: tail => tail ++ [vacant]

@[simp] theorem shifted_length (xs : List ParamPath) : (shifted xs).length = xs.length := by
  cases xs <;> simp [shifted]

/-- A transfer first vacates the current read slot. The next replacement
consumes that temporary, replacing the first entry of the gap. -/
theorem run_relocate (kept gap rest : List ParamPath) (x p : ParamPath) :
    relocate.run (runtime eq lib sorter imports) fuel
      (frame n (kept ++ x :: gap).length kept.length stack ((kept ++ x :: gap) ++ p :: rest) arg) =
      some (.normal, frame n (kept ++ x :: gap).length kept.length stack
        ((kept ++ [p]) ++ (gap ++ [vacant]) ++ rest) arg) := by
  simp [relocate, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, runtime, meaning, mutate, Supply.run, frame, state,
    exchange, unbind]

theorem run_moveIf (kept gap rest : List ParamPath) (p : ParamPath) :
    (Stmt.whenTrue (A := actions) (r := none) (.two .ne (read "w") (read "r")) relocate).run
      (runtime eq lib sorter imports) fuel
      (frame n (kept ++ gap).length kept.length stack ((kept ++ gap) ++ p :: rest) arg) =
      some (.normal, frame n (kept ++ gap).length kept.length stack
        ((kept ++ [p]) ++ shifted gap ++ rest) arg) := by
  rw [Stmt.run]
  cases gap with
  | nil =>
    simp [Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get, runtime,
      meaning, Code.binary, frame, state, shifted]
  | cons x gap =>
    have test :
        (Prove.Source.Typed.Term.eval (meaning eq lib) (Γ := current f)
          (.two .ne (read "w") (read "r"))
          (frame n (kept ++ x :: gap).length kept.length stack ((kept ++ x :: gap) ++ p :: rest) arg))
          = some true := by
      simp [Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
        meaning, Code.binary, frame, state]
    erw [test]
    exact run_relocate kept gap rest x p

/-- Appending to the stack uses the old write cursor. Incrementing
that cursor cannot overflow while there remains an input. -/
theorem run_keep (rest : List ParamPath) (p : ParamPath)
    (stackFits : stack.length + 1 < 2^64) (fits : kept.length + 1 < 2^64) :
    keep.run (runtime eq lib sorter imports) fuel
      (frame n (kept ++ gap).length kept.length stack ((kept ++ gap) ++ p :: rest) arg) =
      some (.normal, frame n (kept ++ gap).length (kept.length + 1) (stack ++ [kept.length])
        ((kept ++ [p]) ++ shifted gap ++ rest) arg) := by
  rw [keep, Stmt.run, run_moveIf]
  simp [thenDo, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, runtime, meaning, Code.binary, Code.literal,
    Option.get, mutate, appendOne, frame, state, stackFits, fits]

end Blood.Compiler.Signature.Vector
