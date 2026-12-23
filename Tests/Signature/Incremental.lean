import Tests.Signature.Edit
import Blood.Compiler.Signature.Note.Execute

namespace Blood.Compiler.Signature.Tests
open Surface.Tests Code
open Overlap (Key)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- The mutable helper available inside sg_note_in. -/
def insertion : Vector.Imports := {insert := checkedInsert}

theorem insertion_ok : Note.Insertion insertion := insert_exact

/-- The outer wrappers receive the source-checked main procedure. -/
def mergeOne (ps : List ParamPath) (p : ParamPath) (through : Bool) : Option (List ParamPath) :=
  (Note.noteIn.execute (excerpt source 203 239)
    (Vector.runtime eqStep queries Vector.sortBy insertion) ps.length
    (ps, p, through, ())).map Prod.fst

/-- Select the actual one-line wrapper, including its call argument. -/
def wrapperSource : Mode → String
  | .plain => excerpt source 198 198
  | .through => excerpt source 202 202

theorem wrapper_source (m : Mode) :
    Surface.parse (wrapperSource m) = some (Note.wrapper m).erase := by
  cases m with
  | plain => exact note_source
  | through => exact note_change_source

/-- Execute the internal read or change wrapper. -/
def insertPath (m : Mode) (ps : List ParamPath) (p : ParamPath) : Option (List ParamPath) :=
  ((Note.wrapper m).execute (wrapperSource m)
    (Vector.runtime eqStep queries Vector.sortBy {note := mergeOne}) 0 (ps, p, ())).map Prod.fst

variable {m : Mode} {ps xs ys : List ParamPath} {p : ParamPath}

theorem merge_eq (cap : ps.length + 1 < 2^64) (fits : p.steps.length < 2^64) (m : Mode) :
    mergeOne ps p (throughFlag m) = Search.note m ps p := by
  rw [mergeOne, Prove.Source.Typed.Control.Routine.execute_eq (fn := Note.noteIn) note_in_source]
  have h := Note.exec_note (eq := eqStep) (sorter := Vector.sortBy) queries_order.toComparisons
    (lookup_library checkedPosition) positions insertion_ok cap fits m
  erw [h]
  cases Search.note m ps p <;> rfl

/-- The two source wrappers preserve the entire behavior of the pure
model, including empty input, redundant paths and all three ranges. -/
theorem insert_eq (cap : ps.length + 1 < 2^64) (fits : p.steps.length < 2^64) (m : Mode) :
    insertPath m ps p = Search.note m ps p := by
  rw [insertPath, Prove.Source.Typed.Control.Routine.execute_eq
    (fn := Note.wrapper m) (wrapper_source m)]
  cases m <;>
    simp [Note.wrapper, Prove.Source.Typed.Control.Routine.exec,
      Prove.Source.Typed.Control.Stmt.run, Prove.Source.Typed.Term.eval, Code.read, Vector.slot,
      Vector.Slot.get, Vector.Slot.set, Prove.Source.resolve, Prove.Source.Ref.get,
      Vector.runtime, meaning, Vector.mutate, merge_eq cap fits] <;>
    cases Search.note _ ps p <;> rfl

theorem insert_canonical (can : Canonical m ps)
    (cap : ps.length + 1 < 2^64) (fits : p.steps.length < 2^64) :
    insertPath m ps p = some (Compact.normalize m (ps ++ [p])).kept := by
  rw [insert_eq cap fits]
  exact Search.note_exact can (by omega) _

/-- Use the checked wrapper at each step, preserving the exact physical order. -/
def insertAll (m : Mode) (ps xs : List ParamPath) := xs.foldlM (insertPath m) ps

/-- Every query introduced by the stream fits the step-index type. -/
def Sized (xs : List ParamPath) := ∀ p ∈ xs, p.steps.length < 2^64

theorem insert_all_eq (m : Mode) (cap : ps.length + xs.length < 2^64) (fits : Sized xs) :
    insertAll m ps xs = Search.accumulate m ps xs := by
  induction xs generalizing ps with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at cap
    rw [insertAll, Search.accumulate, List.foldlM_cons, List.foldlM_cons,
      insert_eq (by omega) (fits x List.mem_cons_self)]
    cases h : Search.note m ps x with
    | none => rfl
    | some next =>
      have bound := Search.note_cost h
      exact ih (ps := next) (by omega) (fun p mem => fits p (List.mem_cons_of_mem _ mem))

/-- The fully linked batch and incremental entry points agree even
when the order and multiplicity of their inputs differ. -/
theorem batch_incremental (m : Mode) (width : xs.length < 2^64) (cap : ys.length < 2^64)
    (fits : Sized xs) (members : ∀ p, p ∈ xs ↔ p ∈ ys) :
    insertAll m [] xs = compactPaths m ys := by
  rw [insert_all_eq m (by simpa) fits, Search.reorder m width members,
    compact_paths_eq Vector.replay_sorts m cap]

end Blood.Compiler.Signature.Tests
