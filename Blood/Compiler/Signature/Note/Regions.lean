import Blood.Compiler.Signature.Note.Program
import Blood.Prove.Source.Typed.Control.Range

namespace Blood.Compiler.Signature.Note
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Signature.Vector (Env Proc Slot slot runtime Imports Sorter actions Supply mutate
  appendOne exchange vacant exchange_boundary read_boundary)
open Prove.Source.Typed.Control (unbind thenDo forRange resume)

/-- The prefix before the insertion position, the contiguous covered
run, and the tail that must survive unchanged. -/
structure Regions where
  /-- Before the insertion point. -/
  front : List ParamPath
  /-- Prefix-covered, possibly with intervening handles. -/
  block : List ParamPath
  /-- Beginning at the first non-descendant, if any. -/
  tail : List ParamPath

namespace Regions

/-- Reassemble the original vector. -/
def table (d : Regions) := d.front ++ d.block ++ d.tail

/-- Number of original paths. -/
def size (d : Regions) := d.front.length + d.block.length + d.tail.length

/-- The exclusive end of the covered region. -/
def stop (d : Regions) := d.front.length + d.block.length

/-- The end position respects the physical vector size. -/
theorem stop_le (d : Regions) : d.stop ≤ d.size := Nat.le_add_right _ _

@[simp] theorem length (d : Regions) : d.table.length = d.size := by simp [table, size, Nat.add_assoc]

/-- Region elements not subsumed by the new path. -/
def survivors (m : Mode) (p : ParamPath) (xs : List ParamPath) :=
  xs.filter fun q => !decide (Subsumes m p q)

/-- The count is computed separately by the first range. -/
def losses (m : Mode) (p : ParamPath) (xs : List ParamPath) :=
  (xs.filter fun q => decide (Subsumes m p q)).length

/-- Paths buffered in kept. -/
def retained (d : Regions) (m : Mode) (p : ParamPath) := survivors m p d.block

/-- The source counter removed. -/
def removed (d : Regions) (m : Mode) (p : ParamPath) := losses m p d.block

/-- Output specified by the splice operation. -/
def result (d : Regions) (m : Mode) (p : ParamPath) :=
  d.front ++ p :: (d.retained m p ++ d.tail)

/-- The two passes partition the covered region even when only some
descendants cross a handle. -/
theorem partition (d : Regions) (m : Mode) (p : ParamPath) :
    (d.retained m p).length + d.removed m p = d.block.length := by
  unfold retained survivors removed losses
  induction d.block with
  | nil => rfl
  | cons x xs ih =>
    by_cases sub : Subsumes m p x <;> simp [sub] <;> omega

theorem result_length (d : Regions) (m : Mode) (p : ParamPath) :
    (d.result m p).length = d.size + 1 - d.removed m p := by
  have h := d.partition m p
  simp [result, size]
  omega

theorem retained_all {d : Regions} {m : Mode} {p : ParamPath} (none : d.removed m p = 0) :
    d.retained m p = d.block := by
  have exact := d.partition m p
  apply List.Sublist.eq_of_length_le (List.filter_sublist ..)
  change d.block.length ≤ (d.retained m p).length
  omega

/-- A region is maximal when every entry is covered and the next is not. -/
structure Maximal (d : Regions) (p : ParamPath) : Prop where
  /-- All of the block passes the loop predicate. -/
  inside : ∀ x ∈ d.block, Covers p x
  /-- On exhaustion no further access is made. -/
  outside : ∀ x, d.tail.head? = some x → ¬Covers p x

/-- The decomposition at the abstract search position. -/
def splitAt (ps : List ParamPath) (p : ParamPath) (pos : Nat) : Regions :=
  ⟨ps.take pos, (ps.drop pos).takeWhile (fun q => decide (Covers p q)),
    (ps.drop pos).dropWhile (fun q => decide (Covers p q))⟩

theorem split_table (ps : List ParamPath) (p : ParamPath) (pos : Nat) :
    (splitAt ps p pos).table = ps := by
  simp [table, splitAt, List.takeWhile_append_dropWhile]

theorem split_maximal (ps : List ParamPath) (p : ParamPath) (pos : Nat) :
    (splitAt ps p pos).Maximal p := by
  constructor
  · intro x mem
    have ok : (splitAt ps p pos).block.all (fun q => decide (Covers p q)) = true :=
      List.all_takeWhile
    exact of_decide_eq_true (List.all_eq_true.mp ok x mem)
  · intro x readAt
    have step := List.head?_dropWhile_not (fun q => decide (Covers p q)) (ps.drop pos)
    unfold splitAt at readAt
    dsimp only at readAt
    rw [readAt] at step
    simpa using step

theorem split_result (m : Mode) (ps : List ParamPath) (p : ParamPath) (pos : Nat) :
    (splitAt ps p pos).result m p = Search.splice m ps p pos := rfl

end Regions

end Blood.Compiler.Signature.Note
