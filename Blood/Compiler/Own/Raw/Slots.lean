import Blood.Compiler.Own.Intern.Capacity

/-! The two ordinal-indexed vectors and the single arena slot of
OwnPathTree. The bit pattern u32.MAX represents absence, including
gaps created by grow_to when a high ordinal arrives first. -/
namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

/-- The distinguished unused index in own_path_root_opt. -/
def missing : UInt32 := 4294967295

/-- Convert a physical slot to a path id. -/
def decode (raw : UInt32) : Option Id :=
  if raw = missing then none else some ⟨raw.toNat⟩

/-- New ids in this range round-trip, and never collide with the marker. -/
theorem decode_ofNat {n : Nat} (fits : n < 2^32 - 1) :
    decode (UInt32.ofNat n) = some ⟨n⟩ := by
  have exact : (UInt32.ofNat n).toNat = n := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have notEmpty : UInt32.ofNat n ≠ missing := by
    intro eq
    rw [eq] at exact
    have last : missing.toNat = 2^32 - 1 := rfl
    omega
  simp [decode, notEmpty, exact]

/-- Source-level behavior of grow_to, abstracting the allocation reserve. -/
def grow (xs : List UInt32) (need : Nat) : List UInt32 :=
  xs ++ List.replicate (need - xs.length) missing

/-- Bounds-checked read with missing for unallocated ordinals. -/
def slot (xs : List UInt32) (i : Nat) : UInt32 := xs[i]?.getD missing

/-- The actual in-place write follows growth by enough slots for i. -/
def put (xs : List UInt32) (i : Nat) (v : UInt32) : List UInt32 :=
  (grow xs (i+1)).set i v

theorem grow_length (xs : List UInt32) (n : Nat) :
    (grow xs n).length = max xs.length n := by
  simp [grow]
  omega

theorem slot_grow (xs : List UInt32) (need i : Nat) :
    slot (grow xs need) i = slot xs i := by
  unfold slot grow
  by_cases h : i < xs.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt h), List.getElem?_replicate,
      List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt h)]
    split <;> rfl

theorem slot_put (xs : List UInt32) (i j : Nat) (v : UInt32) :
    slot (put xs i v) j = if j = i then v else slot xs j := by
  by_cases same : j = i
  · subst j
    have within : i < (grow xs (i+1)).length := by rw [grow_length]; omega
    simp [slot, put, List.getElem?_set_self within]
  · rw [ite_eq_right same, ← slot_grow xs (i+1) j]
    unfold slot put
    rw [List.getElem?_set_ne (Ne.symm same)]

/-- Exact storage representation of the root lookup columns. -/
structure Slots where
  /-- Raw ids, indexed by local ordinal. -/
  locals : List UInt32
  /-- Raw ids, indexed by temporary ordinal. -/
  temps : List UInt32
  /-- At most one arena root. -/
  arena : UInt32
deriving DecidableEq

namespace Slots

/-- Initial columns in own_path_tree_new. -/
def empty : Slots := ⟨[], [], missing⟩

/-- Select one of the three independent storage locations. -/
def get (v : Slots) : Base → UInt32
  | .local i => slot v.locals i
  | .temp i => slot v.temps i
  | .arena => v.arena

/-- Write a newly allocated id. Other names and gaps are preserved. -/
def set (v : Slots) (k : Base) (raw : UInt32) : Slots :=
  match k with
  | .local i => { v with locals := put v.locals i raw }
  | .temp i => { v with temps := put v.temps i raw }
  | .arena => { v with arena := raw }

theorem get_empty (k : Base) : empty.get k = missing := by cases k <;> simp [get, empty, slot]

theorem get_set (v : Slots) (k j : Base) (raw : UInt32) :
    (v.set k raw).get j = if j = k then raw else v.get j := by
  cases k <;> cases j <;> simp [get, set, slot_put]

end Slots
end Blood.Compiler.Own.Raw
