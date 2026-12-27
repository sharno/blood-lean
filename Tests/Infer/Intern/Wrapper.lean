import Blood.Compiler.Infer.Intern.Checker.Execute
import Tests.Infer.Intern.Signature
import Tests.Infer.Intern.Borrow

namespace Blood.Compiler.Infer.Tests.Signature
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported Interner)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000
variable {σ : Type} {ns : List Ty} {ix : Cache σ} {hash : Hash} {row : Ty} {out : Result}

/-- Import calls fail until a source-checked definition is linked. -/
def base (σ : Type) : Library σ where
  gap := fun _ => none
  compound := fun _ => none
  rows := fun _ => none
  size := fun _ _ _ => none
  borrow := fun _ _ _ => none

/-- Neither the diagnostic nor the count check sees the mutable index. -/
def withGap (σ : Type) : Library σ :=
  { base σ with
    gap := fun what => gap.checked gapText (meaning (base σ)) (what, ())
    compound := fun node => compound.checked compoundText (meaning (base σ)) (node, ()) }

theorem compound_eq (σ : Type) (row : Ty) : (withGap σ).compound row = some (aggregate row) :=
  Function.checked_iff.mpr ⟨compound_syntax, rfl⟩

theorem gap_eq (σ : Type) : (withGap σ).gap .malformed = some .malformed :=
  Function.checked_iff.mpr ⟨gap_syntax, Checker.gap_eq (base σ)⟩

/-- Check the entire count guard and its error producer. -/
def checkRows (σ : Type) (ns : List Ty) : Option Verdict := do
  let (answer, _) ← rows.checked .priv "sig_type_rows_fit" (fun _ => .value) rowsText
    (runtime (withGap σ)) 0 (ns, ())
  return answer

theorem rows_eq (σ : Type) (ns : List Ty) : checkRows σ ns = some (check ns.length) := by
  rw [checkRows, Fallible.checked, ite_eq_left rows_syntax, count (gap_eq σ)]
  rfl

/-- Extract the parsed continuation and check the function surrounding it.
The interpreter can execute the early exit for every non-aggregate row. -/
def checkSize (ns : List Ty) (ix : Cache σ) (row : Ty) : Option (Verdict × Cache σ) := do
  let tail ← tailOf sizeText
  let (answer, _, after, _, ()) ← (size tail).checked .priv "sig_type_size_ok_with" sizeModes
    sizeText (runtime (withGap σ)) 0 (ns, ix, row, ())
  return (answer, after)

theorem size_eq (ns : List Ty) (ix : Cache σ) (row : Ty) :
    checkSize ns ix row = if aggregate row then none else some (.ok (), ix) := by
  obtain ⟨source, existsTail⟩ := size_syntax
  obtain ⟨tail, found⟩ := Option.isSome_iff_exists.mp existsTail
  rw [found, Option.map_some] at source
  rw [checkSize, found]
  simp only [Option.bind_eq_bind, Option.bind_some, Fallible.checked, ← source, ↓reduceIte]
  erw [Checker.guard _ (compound_eq σ)]
  cases aggregate row <;> rfl

/-- Every reachable call during fresh allocation has its parsed definition. -/
def imports (hash : Hash) (σ : Type) : Library σ :=
  { withGap σ with
    rows := checkRows σ
    size := checkSize
    borrow := Intern.call hash }

/-- Check the count, the aggregate guard and the borrowed interner
through the signature-layer method. -/
def execute (hash : Hash) : Interner (Cache σ) := fun ns ix row => do
  let (answer, nodes, after, _, ()) ← intern.checkedValue .pub "sig_type_intern_with" modes
    internText (runtime (imports hash σ)) 0 (ns, ix, row, ())
  return (answer, nodes, after)

theorem full (hash : Hash) (ix : Cache σ) (row : Ty) (limit : 2^32 ≤ ns.length) :
    execute hash ns ix row = some (.error .malformed, ns, ix) := by
  have fail : (imports hash σ).rows ns = some (.error .malformed) := by
    rw [imports]
    exact (rows_eq σ ns).trans (by simp [check, Nat.not_lt.mpr limit])
  rw [execute, Fallible.checkedValue, ite_eq_left intern_syntax, rejected row ix fail]
  rfl

theorem success (space : ns.length < 2^32) (plain : aggregate row = false)
    (called : Intern.call hash ns ix.inner row = some out) :
    execute hash ns ix row = some (.ok out.id, out.nodes, ⟨out.index, ix.rest⟩) := by
  have good : (imports hash σ).rows ns = some (.ok ()) :=
    (rows_eq σ ns).trans (by simp [check, space])
  have sized : (imports hash σ).size ns ix row = some (.ok (), ix) :=
    (size_eq ns ix row).trans (by rw [plain]; rfl)
  rw [execute, Fallible.checkedValue, ite_eq_left intern_syntax, accepted good sized called]
  rfl

end Blood.Compiler.Infer.Tests.Signature
