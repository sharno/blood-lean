/-! Canonical unsigned LEB128 for Blood's positional wire codec.
The tenth byte of a u64 may supply only bit 63. A terminating zero
after a continuation byte would be a second encoding of the same value. -/
namespace Blood.Compiler.BIR.Wire

/-- Raw input in wire order. -/
abbrev Bytes := List UInt8

namespace Varint

/-- Low seven bits first. The bound is the maximum number of bytes,
with zero representing an exhausted bound. -/
def digits : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, n =>
    if n < 128 then [UInt8.ofNat n]
    else UInt8.ofNat (128 + n % 128) :: digits fuel (n / 128)

/-- The strictly canonical prefix reader, retaining the unconsumed bytes. -/
def read : Nat → Bytes → Option (Nat × Bytes)
  | 0, _ | _, [] => none
  | fuel + 1, b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else do
      let (hi, tail) ← read fuel rest
      if hi = 0 then none else some (b.toNat - 128 + 128 * hi, tail)

variable {fuel n : Nat} {src tail : Bytes}

/-- A successful parse recovers both the exact encoded prefix and its
numerical range. No alternate encoding or hidden bytes are accepted. -/
theorem exact_prefix (ok : read fuel src = some (n, tail)) :
    src = digits fuel n ++ tail ∧ n < 128 ^ fuel := by
  induction fuel generalizing src n with
  | zero => contradiction
  | succ k ih =>
    cases src with
    | nil => contradiction
    | cons b rest =>
      rw [read] at ok
      rw [Nat.pow_succ]
      have pos : 0 < 128 ^ k := Nat.pow_pos (by decide)
      split at ok
      · rename_i small
        cases ok
        exact ⟨by rw [digits, ite_eq_left small, UInt8.ofNat_toNat]; rfl, by omega⟩
      · rename_i big
        obtain ⟨⟨hi, more⟩, got, result⟩ := Option.bind_eq_some_iff.mp ok
        simp only at result
        split at result <;> try contradiction
        rename_i nonzero
        cases result
        obtain ⟨rfl, bound⟩ := ih got
        have range := b.toNat_lt
        have high : (b.toNat - 128 + 128 * hi) / 128 = hi := by omega
        have low : 128 + (b.toNat - 128 + 128 * hi) % 128 = b.toNat := by omega
        rw [digits, ite_eq_right (by omega), low, high, UInt8.ofNat_toNat]
        exact ⟨rfl, by omega⟩

/-- Every in-range integer is accepted even in a larger stream. -/
theorem roundtrip (room : 0 < fuel) (fit : n < 128 ^ fuel) (tail : Bytes) :
    read fuel (digits fuel n ++ tail) = some (n, tail) := by
  induction fuel generalizing n with
  | zero => contradiction
  | succ k ih =>
    rw [digits]
    split
    · rename_i small
      rw [List.singleton_append, read, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega), ite_eq_left small]
    · rename_i big
      rw [Nat.pow_succ] at fit
      have space : 0 < k := by
        cases k with
        | zero => simp at fit; omega
        | succ => exact Nat.succ_pos _
      have hi := ih space ((Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr fit)
      have low : 128 + n % 128 < 2 ^ 8 := by omega
      rw [List.cons_append, read, UInt8.toNat_ofNat', Nat.mod_eq_of_lt low,
        ite_eq_right (by omega), hi]
      simp [show n / 128 ≠ 0 by omega, Nat.mod_add_div]

/-- A later field cannot change the boundary of a successful read. -/
theorem extend (ok : read fuel src = some (n, tail)) (more : Bytes) :
    read fuel (src ++ more) = some (n, tail ++ more) := by
  obtain ⟨eq, fit⟩ := exact_prefix ok
  have space : 0 < fuel := by cases fuel <;> first | contradiction | exact Nat.succ_pos _
  rw [eq, List.append_assoc, roundtrip space fit]

/-- No encoded integer is a proper prefix of a second in-range integer. -/
theorem unique {m : Nat} {rest : Bytes} (room : 0 < fuel)
    (left : n < 128 ^ fuel) (right : m < 128 ^ fuel)
    (same : digits fuel n ++ tail = digits fuel m ++ rest) : n = m ∧ tail = rest := by
  have one := roundtrip room left tail
  rw [same, roundtrip room right] at one
  cases one
  exact ⟨rfl, rfl⟩

end Varint
end Blood.Compiler.BIR.Wire
