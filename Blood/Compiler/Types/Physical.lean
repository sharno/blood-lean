import Blood.Compiler.Types.Complete

/-! The physical pair key and the synchronized vectors used by the two
type-comparison work lists. -/
namespace Blood.Compiler.Types.Walk

/-- Relation between a decoded key and the two u32 type ordinals it stores. -/
def Fits (p : Pair) : Prop := p.1 < 2^32 ∧ p.2 < 2^32

/-- The compiler packs the low ID first, in the high half of a u64. -/
def pack (p : Pair) : UInt64 := (p.1.toUInt64 <<< 32) ||| p.2.toUInt64

/-- Split at the 32-bit boundary. -/
def unpack (w : UInt64) : Pair := (w.toNat / 2^32, w.toNat % 2^32)

theorem unpack_pack {p : Pair} (h : Fits p) : unpack (pack p) = p := by
  obtain ⟨x, y⟩ := p
  obtain ⟨hx, hy⟩ : x < 2^32 ∧ y < 2^32 := h
  have high : x * 2^32 < 2^64 := by omega
  simp only [unpack, pack, UInt64.toNat_or, UInt64.toNat_shiftLeft, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2^64 by omega),
    Nat.mod_eq_of_lt (show y < 2^64 by omega)]
  rw [show 32 % 2^64 % 64 = 32 by decide, Nat.shiftLeft_eq, Nat.mod_eq_of_lt high,
    Nat.or_div_two_pow, Nat.or_mod_two_pow, Nat.mul_div_cancel _ (by decide),
    Nat.div_eq_of_lt hy, Nat.mul_mod_left, Nat.mod_eq_of_lt hy, Nat.or_zero, Nat.zero_or]

theorem pack_injective {p q : Pair} (hp : Fits p) (hq : Fits q) :
    pack p = pack q ↔ p = q := by
  exact ⟨fun h => by rw [← unpack_pack hp, h, unpack_pack hq], congrArg pack⟩

theorem fits_key {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) : Fits (key x y) := by
  simp only [Fits, key]
  omega

/-- Both physical cache lookups identify exactly the unordered pair. -/
theorem packed_eq (x y u v : UInt32) :
    pack (key x.toNat y.toNat) = pack (key u.toNat v.toNat) ↔
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [pack_injective (fits_key x.toNat_lt y.toNat_lt) (fits_key u.toNat_lt v.toNat_lt),
    key_eq]
  simp only [UInt32.toNat_inj]

theorem packed_mem {seen : List Pair} {p : Pair} (fit : ∀ q ∈ seen, Fits q) (hp : Fits p) :
    pack p ∈ seen.map pack ↔ p ∈ seen := by
  rw [List.mem_map]
  constructor
  · rintro ⟨q, h, eq⟩
    rwa [← (pack_injective (fit q h) hp).mp eq]
  · exact fun h => ⟨p, h, rfl⟩

/-- Append column vectors separately, as the two compiler loops do. -/
structure Columns where
  /-- Physical storage of the left work list. -/
  left : List Nat
  /-- Physical storage of the right work list. -/
  right : List Nat
  /-- No comparison can consume an unpaired ID. -/
  aligned : left.length = right.length

namespace Columns

/-- Logical order before taking the cursor or top into account. -/
def rows (c : Columns) : List Pair := c.left.zip c.right

/-- Append a batch in storage order. -/
def push (c : Columns) (xs : List Pair) : Columns :=
  ⟨c.left ++ xs.map Prod.fst, c.right ++ xs.map Prod.snd, by simp [c.aligned]⟩

theorem rows_push (c : Columns) (xs : List Pair) : (c.push xs).rows = c.rows ++ xs := by
  simp only [push, rows, List.zip_append c.aligned, List.zip_map']
  exact congrArg _ (List.map_id xs)

/-- Child positions produced by `count - 1 - i` are exactly reverse order. -/
theorem reverse_indices (count : Nat) :
    (List.range count).map (fun i => count - 1 - i) = (List.range count).reverse := by
  apply List.ext_getElem
  · simp
  · intro i _ h
    rw [List.getElem_map, List.getElem_reverse h, List.getElem_range, List.getElem_range,
      List.length_range]

theorem stack (c : Columns) (kids : List Pair) :
    (c.push kids.reverse).rows.reverse = Order.stack.add c.rows.reverse kids := by
  simp [rows_push, Order.add]

theorem queue (c : Columns) (kids : List Pair) (cursor : Nat) (h : cursor ≤ c.rows.length) :
    (c.push kids).rows.drop cursor = Order.queue.add (c.rows.drop cursor) kids := by
  rw [rows_push, List.drop_append_of_le_length h, Order.add]

end Columns
end Blood.Compiler.Types.Walk
