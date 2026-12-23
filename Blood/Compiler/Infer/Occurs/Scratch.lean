import Blood.Compiler.Infer.Table

namespace Blood.Compiler.Infer.Occurs

/-- The three scratch fields used only by the occurs check. Old work
and marks can be retained between calls. -/
structure Scratch where
  /-- Per-node generation stamps. -/
  seen : List UInt32
  /-- Most recently allocated generation. -/
  gen : UInt32
  /-- The complete queue, including entries already processed. -/
  work : List TypeId
deriving Repr, DecidableEq

namespace Scratch

/-- Initial state in InferTable.new. -/
def empty : Scratch := ⟨[], 0, []⟩

/-- Entries outside the current body are constrained too. They can
become visible again when the type table grows. -/
def Valid (s : Scratch) : Prop := ∀ v ∈ s.seen, v.toNat ≤ s.gen.toNat

/-- The vector contract of compiler.grow_to with a zero stamp. -/
def grow (seen : List UInt32) (n : Nat) : List UInt32 :=
  seen ++ List.replicate (n - seen.length) 0

/-- A wrapped generation clears every previously allocated slot,
including capacity retained from larger bodies. -/
def start (s : Scratch) (n : Nat) (first : TypeId) : Scratch :=
  let grown := grow s.seen n
  let gen := s.gen + 1
  if gen = 0 then ⟨List.replicate grown.length 0, 1, [first]⟩
  else ⟨grown, gen, [first]⟩

/-- A hit is possible only at a physical stamp matching this run. -/
def visited (s : Scratch) (k : Nat) : Bool := s.seen[k]? == some s.gen

/-- Freshen one stamp, without enqueuing any work yet. -/
def mark (s : Scratch) (k : Nat) : Scratch := { s with seen := s.seen.set k s.gen }

/-- A source loop appends children in their original order. -/
def enqueue (s : Scratch) (kids : List TypeId) : Scratch := { s with work := s.work ++ kids }

variable {s : Scratch} {v : UInt32} {n k : Nat} {first : TypeId}

theorem empty_valid : empty.Valid := by simp [Valid, empty]

theorem grow_length (seen : List UInt32) (n : Nat) : (grow seen n).length = max seen.length n := by
  simp [grow]
  omega

theorem start_length (s : Scratch) (n : Nat) (first : TypeId) :
    (s.start n first).seen.length = max s.seen.length n := by
  simp only [start]
  split <;> simp [grow_length]

theorem start_work (s : Scratch) (n : Nat) (first : TypeId) :
    (s.start n first).work = [first] := by simp only [start]; split <;> rfl

theorem successor (gen : UInt32) (ok : gen + 1 ≠ 0) : gen.toNat < (gen + 1).toNat := by
  have bound := UInt32.toNat_lt gen
  have small : gen.toNat + 1 < 2^32 := by
    apply Nat.lt_of_not_le
    intro high
    have eq : gen.toNat + 1 = 2^32 := by omega
    apply ok
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_one, eq, Nat.mod_self]
    rfl
  rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt small]
  exact Nat.lt_succ_self _

theorem Valid.fresh (ok : s.Valid) (hit : v ∈ (s.start n first).seen) :
    v.toNat < (s.start n first).gen.toNat := by
  simp only [start] at hit ⊢
  split at hit
  · rename_i wrap
    rw [ite_eq_left wrap]
    obtain rfl := (List.mem_replicate.mp hit).2
    exact Nat.zero_lt_one
  · rename_i next
    rw [ite_eq_right next]
    rcases List.mem_append.mp hit with old | zero
    · exact Nat.lt_of_le_of_lt (ok _ old) (successor _ next)
    · obtain rfl := (List.mem_replicate.mp zero).2
      exact Nat.lt_of_le_of_lt (Nat.zero_le _) (successor _ next)

theorem Valid.start (ok : s.Valid) (n : Nat) (first : TypeId) : (s.start n first).Valid :=
  fun _ h => Nat.le_of_lt (ok.fresh h)

theorem Valid.unseen (ok : s.Valid) (n : Nat) (first : TypeId) (k : Nat) :
    (s.start n first).visited k = false := by
  simp only [visited, beq_eq_false_iff_ne]
  intro hit
  exact Nat.lt_irrefl _ (ok.fresh (List.mem_of_getElem? hit))

theorem Valid.mark (ok : s.Valid) (k : Nat) : (s.mark k).Valid := by
  intro x member
  rcases List.mem_or_eq_of_mem_set member with old | equality
  · exact ok _ old
  · subst x
    exact Nat.le_refl _

theorem visited_mark (s : Scratch) (hk : k < s.seen.length) (j : Nat) :
    (s.mark k).visited j = (decide (k = j) || s.visited j) := by
  by_cases eq : k = j
  · subst j
    simp [visited, mark, List.getElem?_set_self hk]
  · simp [mark, visited, eq, List.getElem?_set_ne eq]

end Scratch
end Blood.Compiler.Infer.Occurs
