import Blood.Compiler.Infer.Intern.Checker.Code

namespace Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported)
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Function Term)
open Prove.Source.Typed.Control (Passing Fallible)
open Prove.Source.Typed.Control.Fallible (run proceed exec execValue)

variable {σ : Type} {lib : Library σ} {ns : List Ty} {ix after : Cache σ}
  {row : Ty} {out : Result} {e : Unsupported}

theorem gap_eq (lib : Library σ) :
    gap.body.run (meaning lib) (.malformed, ()) = some .malformed := rfl

/-- There are exactly 2^32 admissible IDs including zero. -/
def check (n : Nat) : Verdict :=
  if n < 2^32 then .ok () else .error .malformed

theorem count (available : lib.gap .malformed = some .malformed) (ns : List Ty) :
    rows.exec (runtime lib) 0 (ns, ()) = some (check ns.length, ns, ()) := by
  by_cases fits : ns.length < 2^32
  · have no : ¬ ns.length > 2^32 - 1 := by omega
    simp [rows, exec, run, runtime, meaning, Term.eval, Ref.get, check, fits, no]
  · have yes : ns.length > 2^32 - 1 := by omega
    simp [rows, exec, run, runtime, meaning, Term.eval, Ref.get, check, fits, yes, available]

/-- A non-aggregate returns before the unknown continuation is reached.
Entering that continuation deliberately has no successful evaluation. -/
theorem guard (lib : Library σ) (linked : ∀ row, lib.compound row = some (aggregate row))
    (tail : Surface.Expr) (ns : List Ty) (ix : Cache σ) (row : Ty) :
    (size tail).exec (runtime lib) 0 (ns, ix, row, ()) =
      if aggregate row then none else some (.ok (), ns, ix, row, ()) := by
  simp [size, exec, run, runtime, meaning, Term.eval, Ref.get, linked, act]
  cases aggregate row <;> rfl

/-- Failure of the first guard precedes any access to the inner index. -/
theorem rejected (row : Ty) (ix : Cache σ) (failed : lib.rows ns = some (.error e)) :
    intern.execValue (runtime lib) 0 (ns, ix, row, ()) = some (.error e, ns, ix, row, ()) := by
  simp [intern, execValue, run, proceed, runtime, act, Ref.get, failed]

/-- The size call could itself modify the cache before propagating
a diagnostic. No later call would overwrite that update. -/
theorem denied (fit : lib.rows ns = some (.ok ()))
    (failed : lib.size ns ix row = some (.error e, after)) :
    intern.execValue (runtime lib) 0 (ns, ix, row, ()) = some (.error e, ns, after, row, ()) := by
  simp [intern, execValue, run, proceed, runtime, act, Ref.get, Ref.set, fit, failed]

/-- On success the canonical interner changes only its own field.
The table and type ID are exactly the values returned by the method. -/
theorem accepted (fit : lib.rows ns = some (.ok ()))
    (sized : lib.size ns ix row = some (.ok (), after))
    (called : lib.borrow ns after.inner row = some out) :
    intern.execValue (runtime lib) 0 (ns, ix, row, ()) =
      some (.ok out.id, out.nodes, ⟨out.index, after.rest⟩, row, ()) := by
  simp [intern, execValue, run, proceed, runtime, act, Ref.get, Ref.set, fit, sized, called]

end Blood.Compiler.Infer.Intern.Checker
