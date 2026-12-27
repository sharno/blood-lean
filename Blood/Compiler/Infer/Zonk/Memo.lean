import Blood.Compiler.Infer.Occurs.Scratch

namespace Blood.Compiler.Infer.Zonk

/-- The cache stores the root variable rather than a copy of its origin. -/
inductive Slot where
  /-- Never filled in this generation. -/
  | fresh
  /-- Resolving children. A second visit signals a cycle. -/
  | active
  /-- All descendants have been closed. -/
  | done (ty : TypeId)
  /-- First unbound representative encountered during the walk. -/
  | unresolved (v : Var)
  /-- A malformed descendant was encountered. -/
  | malformed
deriving DecidableEq, Repr

/-- Separate columns mirror the physical generation-stamped cache.
Only a matching stamp makes the corresponding value observable. -/
structure Memo where
  /-- Generation stamp for each allocated slot. -/
  seen : List UInt32
  /-- Retained values may outlive an entire type table. -/
  values : List Slot
  /-- Last allocated generation. -/
  gen : UInt32
deriving DecidableEq, Repr

namespace Memo

/-- Scratch columns at construction. -/
def empty : Memo := ⟨[], [], 0⟩

/-- Before a call, every stamp must be old enough and the columns aligned. -/
structure Valid (m : Memo) : Prop where
  /-- Every stamp has a corresponding value. -/
  aligned : m.values.length = m.seen.length
  /-- A retained entry cannot already use tomorrow's generation. -/
  bounded : ∀ v ∈ m.seen, v.toNat ≤ m.gen.toNat

theorem empty_valid : empty.Valid := ⟨rfl, by simp [empty]⟩

/-- Growth is monotone even if the current type table has shrunk. -/
def grow (m : Memo) (n : Nat) : Memo :=
  let extra := n - m.seen.length
  ⟨m.seen ++ List.replicate extra 0, m.values ++ List.replicate extra .fresh, m.gen⟩

/-- Zero is reserved for an unused slot. On wrap, every stamp is
cleared, including spare entries beyond the current table. -/
def renew (m : Memo) : Memo :=
  let g := m.gen + 1
  if g = 0 then ⟨List.replicate m.seen.length 0, m.values, 1⟩
  else { m with gen := g }

/-- The order of renumbering and extension in InferTable.begin_zonk. -/
def start (m : Memo) (n : Nat) : Memo := m.renew.grow n

/-- Missing or stale stamps skip the second vector read. An absent
value under a matching stamp is a physical execution failure. -/
def read (m : Memo) (i : Nat) : Option Slot :=
  if m.seen[i]? = some m.gen then m.values[i]? else some .fresh

/-- The caller must establish both bounds. All writes publish the
current generation, including error results and the active marker. -/
def put (m : Memo) (i : Nat) (slot : Slot) : Memo :=
  ⟨m.seen.set i m.gen, m.values.set i slot, m.gen⟩

variable {m : Memo} {n i j : Nat}

theorem grow_length (m : Memo) (n : Nat) : (m.grow n).seen.length = max m.seen.length n := by
  simp [grow]; omega

theorem renew_length (m : Memo) : m.renew.seen.length = m.seen.length := by
  simp only [renew]
  split <;> simp

theorem start_length (m : Memo) (n : Nat) : (m.start n).seen.length = max m.seen.length n := by
  rw [start, grow_length, renew_length]

theorem Valid.grow (ok : m.Valid) (n : Nat) : (m.grow n).Valid := by
  refine ⟨by simp [Memo.grow, ok.aligned], ?_⟩
  intro v h
  rcases List.mem_append.mp h with prior | zero
  · exact ok.bounded v prior
  · obtain rfl := (List.mem_replicate.mp zero).2
    exact Nat.zero_le _

theorem Valid.fresh (ok : m.Valid) {v : UInt32} (hit : v ∈ m.renew.seen) :
    v.toNat < m.renew.gen.toNat := by
  simp only [renew] at hit ⊢
  split at hit
  · rename_i wrap
    rw [ite_eq_left wrap]
    obtain rfl := (List.mem_replicate.mp hit).2
    exact Nat.zero_lt_one
  · rename_i next
    rw [ite_eq_right next]
    exact Nat.lt_of_le_of_lt (ok.bounded _ hit) (Occurs.Scratch.successor _ next)

theorem Valid.start (ok : m.Valid) (n : Nat) : (m.start n).Valid := by
  have renewed : m.renew.Valid :=
    ⟨by rw [renew_length]; simp only [renew]; split <;> exact ok.aligned,
      fun _ hit => Nat.le_of_lt (ok.fresh hit)⟩
  exact renewed.grow n

theorem gen_pos (m : Memo) (n : Nat) : (m.start n).gen ≠ 0 := by
  change m.renew.gen ≠ 0
  simp only [renew]
  split
  · exact (by decide : (1 : UInt32) ≠ 0)
  · exact ‹m.gen + 1 ≠ 0›

theorem Valid.unseen (ok : m.Valid) (n i : Nat) : (m.start n).read i = some .fresh := by
  refine ite_eq_right ?_
  intro hit
  rcases List.mem_append.mp (List.mem_of_getElem? hit) with old | zero
  · exact Nat.lt_irrefl m.renew.gen.toNat (ok.fresh old)
  · exact gen_pos m n (List.mem_replicate.mp zero).2

theorem Valid.put (ok : m.Valid) (i : Nat) (slot : Slot) : (m.put i slot).Valid := by
  refine ⟨by simp [Memo.put, ok.aligned], ?_⟩
  intro v hit
  rcases List.mem_or_eq_of_mem_set hit with prior | eq
  · exact ok.bounded v prior
  · subst v
    exact Nat.le_refl _

theorem read_put (ok : m.Valid) (inside : i < m.seen.length) (slot : Slot) (j : Nat) :
    (m.put i slot).read j = if i = j then some slot else m.read j := by
  by_cases eq : i = j
  · subst j
    have val : i < m.values.length := by rw [ok.aligned]; exact inside
    simp [put, read, List.getElem?_set_self inside, List.getElem?_set_self val]
  · simp [put, read, List.getElem?_set_ne eq, eq]

theorem grow_eq (m : Memo) (room : n ≤ m.seen.length) : m.grow n = m := by
  simp [grow, Nat.sub_eq_zero_of_le room]

/-- Check the length before consulting a stamp. On a new row the
source grows both vectors and bypasses the old-value dispatch. -/
def openAt (m : Memo) (i : Nat) : Option (Slot × Memo) :=
  if m.seen.length ≤ i then some (.fresh, m.grow (i + 1)) else do return (← m.read i, m)

theorem openAt_eq (m : Memo) (inside : i < m.seen.length) :
    m.openAt i = (m.read i).map (fun slot => (slot, m)) := by
  simp [openAt, Nat.not_le.mpr inside, Option.map_eq_bind, Function.comp_def]

theorem Valid.read (ok : m.Valid) (i : Nat) : ∃ entry, m.read i = some entry := by
  unfold Memo.read
  split
  · rename_i same
    have inside := (List.getElem?_eq_some_iff.mp same).choose
    exact ⟨_, List.getElem?_eq_getElem (ok.aligned.symm ▸ inside)⟩
  · exact ⟨_, rfl⟩

theorem read_grow (m : Memo) (i n : Nat) (pos : m.gen ≠ 0) (ok : m.Valid) :
    (m.grow n).read i = m.read i := by
  by_cases old : i < m.seen.length
  · have val : i < m.values.length := by rw [ok.aligned]; exact old
    simp [Memo.read, grow, List.getElem?_append_left old, List.getElem?_append_left val]
  · have out := Nat.le_of_not_gt old
    have miss : (m.grow n).seen[i]? ≠ some m.gen := by
      simp only [grow, List.getElem?_append_right out]
      intro eq
      exact pos (List.mem_replicate.mp (List.mem_of_getElem? eq)).2
    simp only [Memo.read, show (m.grow n).gen = m.gen from rfl, miss, List.getElem?_eq_none out,
      reduceCtorEq, ↓reduceIte]

end Memo
end Blood.Compiler.Infer.Zonk
