import Blood.Compiler.BIR.Wire.Module

namespace Blood.Compiler.BIR.Wire
open Codec

namespace Layout

variable {α β : Type} {xs : List α} {ys : List β} {i : Nat} {x : α}

/-- Validate both sides of a pair of parallel tables. Running out of
either table early is an error even when its common prefix agrees. -/
def aligned (check : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => check x y && aligned check xs ys
  | [], _ :: _ | _ :: _, [] => false

variable {check : α → β → Bool}

theorem aligned_length (ok : aligned check xs ys = true) : xs.length = ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [aligned, Bool.and_eq_true] at ok
      exact congrArg Nat.succ (ih ok.2)

/-- Every lookup into the first table has a corresponding checked row
at the same index in the second one. -/
theorem aligned_get (ok : aligned check xs ys = true) (get : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ check x y = true := by
  induction xs generalizing ys i with
  | nil => contradiction
  | cons a xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [aligned, Bool.and_eq_true] at ok
      cases i with
      | zero => cases get; exact ⟨y, rfl, ok.1⟩
      | succ j => exact ih (ys := ys) (i := j) ok.2 get

/-- Numbered tables use their position as the identity. -/
def numbered (test : Nat → α → Bool) (rows : List α) : Bool :=
  rows.zipIdx.all fun (value, pos) => test pos value

theorem numbered_get {test : Nat → α → Bool} (ok : numbered test xs = true)
    (get : xs[i]? = some x) : test i x = true := by
  have pair : (xs.zipIdx)[i]? = some (x, i) := by simp [List.getElem?_zipIdx, get]
  exact List.all_eq_true.mp ok _ (List.mem_of_getElem? pair)

/-- A single context fixes the tables used by every operand, including
ghost accesses in the frame and counted ownership metadata. -/
structure Tables where
  /-- Global references and types. -/
  program : Module
  /-- Local storage, registers, blocks and ghost state. -/
  func : Function

namespace Tables

/-- Number of available slots. -/
def slots (t : Tables) := t.func.code.slots.length
/-- Number of available registers. -/
def regs (t : Tables) := t.func.code.regs.length
/-- Number of control-flow blocks. -/
def blocks (t : Tables) := t.func.code.blocks.length

/-- A type reference. -/
def ty (t : Tables) (i : Id .type) : Bool := i.index < t.program.types.length
/-- A register reference. -/
def reg (t : Tables) (i : Id .reg) : Bool := i.index < t.regs
/-- A slot reference. -/
def localSlot (t : Tables) (i : Id .slot) : Bool := i.index < t.slots
/-- A block reference. -/
def label (t : Tables) (i : Id .block) : Bool := i.index < t.blocks
/-- A loan reference. -/
def loan (t : Tables) (i : Id .loan) : Bool := i.index < t.func.frames.loans.val

/-- Ranges are checked against the actual rows, without expanding the
run-length encoding. -/
def liveSet (t : Tables) (ids : List (Id .reg)) : Bool :=
  ids.length ≤ t.regs && ids.all t.reg

/-- A register may die on the last use or have no uses at all. Slot
changes are distinct and sorted in the producer's representation. -/
def liveness (t : Tables) (r : InstState) : Bool :=
  t.liveSet r.dead && t.liveSet r.single && r.unused.all t.reg &&
  r.changes.all (fun pair => t.localSlot pair.1) &&
  (r.changes.zip r.changes.tail).all (fun (a, b) => a.1.index < b.1.index)

/-- This compares the dense row width as a natural number. An attacker
cannot allocate a full expanded run or wrap its length during checking. -/
def countedBlock (t : Tables) (b : Block) (row : BlockState) : Bool :=
  (row.entry.map Run.size).sum == t.slots &&
  row.insts.length == b.insts.length && t.liveSet row.dead && row.insts.all t.liveness

/-- The counted and executable tables must have the same shape. -/
def counts (t : Tables) : Bool :=
  t.func.counted.regs.length == t.regs && t.func.counted.slots.length == t.slots &&
  t.slots * t.blocks ≤ maxBytes && aligned t.countedBlock t.func.code.blocks t.func.counted.blocks

variable {t : Tables}

/-- Any block has a complete initialization row and one liveness record
per instruction. -/
theorem counts_get {b : Block} (ok : t.counts = true) (get : t.func.code.blocks[i]? = some b) :
    ∃ row, t.func.counted.blocks[i]? = some row ∧
      (expand row.entry).length = t.slots ∧ row.insts.length = b.insts.length ∧
      ∀ inst ∈ row.insts, t.liveness inst = true := by
  simp only [counts, Bool.and_eq_true] at ok
  obtain ⟨r, hit, valid⟩ := aligned_get ok.2 get
  simp only [countedBlock, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at valid
  exact ⟨r, hit, (expand_length r.entry).trans valid.1.1.1, valid.1.1.2, valid.2⟩

end Tables
end Layout
end Blood.Compiler.BIR.Wire
