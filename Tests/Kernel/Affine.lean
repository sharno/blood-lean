import Tests.Kernel.OffsetFacts
import Blood.Prove.Stamped.Affine

namespace Blood.Prove.Numeric.Kernel.Affine
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- The source signatures distinguish the addend from the magnitude. -/
def sub : Procedure :=
  ⟨⟨"affine_u_mul_sub_exact", [("x", .uint), ("sc", .uint), ("mag", .uint), ("max", .uint)],
    .mulSub⟩, fun f => some (mulSubExact f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

/-- Addition yields an option because the result is nonnegative. -/
def add : Procedure :=
  ⟨⟨"affine_u_mul_add_exact", [("x", .uint), ("sc", .uint), ("add", .uint), ("max", .uint)],
    .maybe .uint⟩, fun f => some (mulAddExact f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

private def classify (cap v : UInt64) : Option MulSub :=
  if decide (v ≤ cap) then some (.inRange v) else some .aboveMax

private def subCode (p : WideProduct) (mag cap : UInt64) : Option MulSub :=
  if decide (p.hi = 0) then
    if decide (p.lo < mag) then some .belowZero else
      (subtract p.lo mag).bind (classify cap)
  else
    let fits := if decide (p.hi = 1) then some (decide (p.lo < mag)) else some false
    fits.bind fun ok =>
      if ok then classify cap (p.lo - mag) else some .aboveMax

private def addCode (p : WideProduct) (inc cap : UInt64) : Option (Option UInt64) :=
  let small := if decide (p.hi = 0) then some (decide (p.lo ≤ cap)) else some false
  let fits := small.bind fun ok => if ok then
    (subtract cap p.lo).bind fun room => some (decide (inc ≤ room)) else some false
  fits.bind fun valid => if valid then
    ((narrow (p.lo.toNat + inc.toNat)).bind fun v => some (some v)).bind some
    else some none

theorem sub_link : Control.link Clamps.library (excerpt affine 7 19) =
    some (sub :: Clamps.library) := by
  apply Control.link_eq
  have parsed : Control.read Clamps.library sub.header (excerpt affine 7 19) =
      some (fun f => subCode (mulWide f.1 f.2.1) f.2.2.1 f.2.2.2.1) := by
    kernel_rfl
  erw [parsed]
  apply congrArg some
  funext ⟨x, k, m, cap, _⟩
  change subCode _ _ _ = some (mulSubExact x k m cap)
  simp only [subCode, mulSubExact, decide_eq_true_eq]
  split
  · split
    · rfl
    · rename_i h
      rw [UInt64.lt_iff_toNat_lt] at h
      rw [subtract_ok (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt h)), Option.bind_some]
      simp only [classify, decide_eq_true_eq]
      split <;> rfl
  · by_cases one : (mulWide x k).hi = 1
    · simp only [one, ↓reduceIte, Option.bind_some, decide_eq_true_eq, true_and, classify]
      split <;> first | rfl | split <;> rfl
    · simp only [one, ↓reduceIte, Option.bind_some, Bool.false_eq_true, false_and]

theorem add_link : Control.link (sub :: Clamps.library) (excerpt affine 22 25) =
    some (add :: sub :: Clamps.library) := by
  apply Control.link_eq
  have parsed : Control.read (sub :: Clamps.library) add.header (excerpt affine 22 25) =
      some (fun f => addCode (mulWide f.1 f.2.1) f.2.2.1 f.2.2.2.1) := by
    kernel_rfl
  erw [parsed]
  apply congrArg some
  funext ⟨x, k, inc, cap, _⟩
  change addCode _ _ _ = some (mulAddExact x k inc cap)
  unfold addCode mulAddExact
  generalize mulWide x k = p
  simp only [decide_eq_true_eq]
  by_cases zero : p.hi = 0
  · by_cases room : p.lo ≤ cap
    · simp only [zero, room, true_and, ↓reduceIte, subtract_ok room, Option.bind_some,
        decide_eq_true_eq]
      split
      · rename_i fits
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ room] at fits
        rw [UInt64.le_iff_toNat_le] at room
        have := cap.toNat_lt
        have small : p.lo.toNat + inc.toNat < 2^64 := by omega
        rw [narrow, ite_eq_left small]
        rfl
      · rfl
    · simp [zero, room]
  · simp only [zero, false_and, ↓reduceIte, Option.bind_some, Bool.false_eq_true]

/-- Exact range classification for positive and negative offsets. -/
def products := add :: sub :: Clamps.library

/-- Typed floor and cap computations. -/
def floor : Procedure :=
  ⟨⟨"scaled_floor_u", [("la", .uint), ("sc", .uint), ("c", .sint), ("max_b", .uint)],
    .maybe .uint⟩, fun f => some (scaledFloor f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

/-- The upper bound has three possible relations to the type's range. -/
def top : Procedure :=
  ⟨⟨"scaled_top_u", [("ha", .uint), ("sc", .uint), ("c", .sint), ("max_b", .uint)],
    .mulSub⟩, fun f => some (scaledTop f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

private def floorCases (v : MulSub) : Option (Option UInt64) :=
  let below := if form .mulSub v == .belowZero then some () else none
  let exact := match v with | .inRange z => some (z, ()) | .belowZero | .aboveMax => none
  let above := if form .mulSub v == .aboveMax then some () else none
  ([below.map (fun _ => some (some 0)), exact.map (fun f => some (some f.1)),
    above.map (fun _ => some none)].findSome? id).join

private def topCases (v : Option UInt64) : Option MulSub :=
  let left := (v.map (fun x => (x, ()))).map fun f => some (MulSub.inRange f.1)
  let right := if form (.maybe .uint) v == .absent then some () else none
  ([left, right.map (fun _ => some .aboveMax)].findSome? id).join

private def floorCode (x d : UInt64) (c : Int64) (cap : UInt64) :=
  if decide (c ≤ 0) then some (mulAddExact x d (unsignedAbs c) cap)
  else floorCases (mulSubExact x d c.toUInt64 cap)

private def topCode (x d : UInt64) (c : Int64) (cap : UInt64) :=
  if decide (c < 0) then some (mulSubExact x d (unsignedAbs c) cap)
  else topCases (mulAddExact x d c.toUInt64 cap)

theorem floor_link : Control.link products (excerpt kernel 483 493) =
    some (floor :: products) := by
  apply Control.link_eq
  have parsed : Control.read products floor.header (excerpt kernel 483 493) =
      some (fun f => floorCode f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
    rw [Control.read, read_update 483 493 (by decide)]
    kernel_rfl
  erw [parsed]
  apply congrArg some
  funext ⟨x, k, c, cap, _⟩
  simp only [floorCode, scaledFloor, decide_eq_true_eq]
  split
  · rfl
  · cases mulSubExact x k c.toUInt64 cap <;> rfl

theorem top_link : Control.link (floor :: products) (excerpt kernel 496 505) =
    some (top :: floor :: products) := by
  apply Control.link_eq
  have parsed : Control.read (floor :: products) top.header (excerpt kernel 496 505) =
      some (fun f => topCode f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
    rw [Control.read, read_update 496 505 (by decide)]
    kernel_rfl
  erw [parsed]
  apply congrArg some
  funext ⟨x, k, c, cap, _⟩
  simp only [topCode, scaledTop, decide_eq_true_eq]
  split
  · rfl
  · cases mulAddExact x k c.toUInt64 cap <;> rfl

/-- Both scaled solvers receive the same checked helpers. -/
def library := top :: floor :: products

/-- Load the imported definitions before the local helpers that call them. -/
def module := (((Clamps.module.append (excerpt affine 7 19)).append (excerpt affine 22 25)).append
  (excerpt kernel 483 493)).append (excerpt kernel 496 505)

theorem exact_library : module.load = some library :=
  Control.Module.load_append (Control.Module.load_append (Control.Module.load_append
    (Control.Module.load_append Clamps.exact_library sub_link) add_link) floor_link) top_link

theorem preserves : Preserves library := by
  simp only [library, products, preserves_cons, Clamps.preserves, and_true]
  exact ⟨fun _ _ => ⟨_, rfl, True.intro⟩, fun _ _ => ⟨_, rfl, fun _ _ => True.intro⟩,
    fun _ _ => ⟨_, rfl, fun _ _ => True.intro⟩, fun _ _ => ⟨_, rfl, True.intro⟩⟩

end Blood.Prove.Numeric.Kernel.Affine
