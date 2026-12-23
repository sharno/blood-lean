import Blood.Compiler.Signature.Order

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

/-- Changes and held loans distinguish a handle from the storage
reached through it. Ordinary reads and type slots use every prefix. -/
inductive Mode where
  /-- All descendants are covered. -/
  | plain
  /-- A handle crossing starts a new group. -/
  | through
deriving DecidableEq

/-- A handle step, including an unknown element index. -/
def handle : Key → Bool
  | .deref | .index () => true
  | .field .. | .payload .. | .unionField .. => false

/-- Shortest prefix which has passed every handle in the full path. -/
def floor : List Key → Nat
  | [] => 0
  | x :: xs =>
    let rest := floor xs
    if rest = 0 ∧ handle x = false then 0 else rest + 1

theorem floor_length (xs : List Key) : floor xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [floor, List.length_cons]
    dsimp only
    split <;> omega

/-- A stepwise reading of the numeric bound. -/
theorem floor_le (xs : List Key) (k : Nat) :
    floor xs ≤ k ↔ ∀ x ∈ xs.drop k, handle x = false := by
  induction xs generalizing k with
  | nil => simp [floor]
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [floor, ← show floor xs = 0 ↔ ∀ y ∈ xs, handle y = false by simpa using ih 0,
        and_comm]
    | succ k =>
      rw [List.drop_succ_cons, ← ih]
      simp only [floor]
      split <;> omega

/-- Minimum path length that could subsume this path under the mode. -/
def cutoff : Mode → List Key → Nat
  | .plain, _ => 0
  | .through, xs => floor xs

theorem cutoff_length (m : Mode) (xs : List Key) : cutoff m xs ≤ xs.length := by
  cases m
  · exact Nat.zero_le _
  · exact floor_length xs

/-- Declarative version of sg_subsumes, independent of the scan. -/
structure Subsumes (m : Mode) (a b : ParamPath) : Prop extends Covers a b where
  /-- In through mode the suffix contains only non-handle steps. -/
  long : cutoff m b.steps ≤ a.steps.length

variable {m : Mode} {a b c : ParamPath}

instance (m : Mode) (a b : ParamPath) : Decidable (Subsumes m a b) :=
  decidable_of_iff (Covers a b ∧ cutoff m b.steps ≤ a.steps.length)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toCovers, h.long⟩⟩

theorem plain : Subsumes .plain a b ↔ Covers a b :=
  ⟨Subsumes.toCovers, fun ab => ⟨ab, Nat.zero_le _⟩⟩

theorem through : Subsumes .through a b ↔
    Covers a b ∧ ∀ x ∈ b.steps.drop a.steps.length, handle x = false :=
  ⟨fun h => ⟨h.toCovers, (floor_le _ _).mp h.long⟩, fun h => ⟨h.1, (floor_le _ _).mpr h.2⟩⟩

theorem Subsumes.refl (m : Mode) (a : ParamPath) : Subsumes m a a :=
  ⟨.refl _, cutoff_length m _⟩

theorem Subsumes.le (ab : Subsumes m a b) : Le a b := ab.toCovers.le

theorem Subsumes.antisymm (ab : Subsumes m a b) (ba : Subsumes m b a) : a = b :=
  ab.le.antisymm ba.le

private theorem floor_mono {xs ys : List Key} (h : xs <+: ys) : floor xs ≤ floor ys := by
  obtain ⟨tail, rfl⟩ := h
  apply (floor_le _ _).mpr
  intro x mem
  apply (floor_le _ _).mp (Nat.le_refl _)
  rw [List.drop_append]
  exact List.mem_append_left _ mem

theorem Covers.monotone (ab : Covers a b) (m : Mode) :
    cutoff m a.steps ≤ cutoff m b.steps := by
  cases m
  · exact Nat.le_refl 0
  · exact floor_mono ab.prefixOf

/-- The cutoff is invariant under non-handle extension. Conversely a
new handle must put the cutoff strictly beyond the old length. -/
theorem Subsumes.same_cutoff (ab : Subsumes m a b) : cutoff m a.steps = cutoff m b.steps := by
  apply Nat.le_antisymm (ab.toCovers.monotone m)
  cases m with
  | plain => exact Nat.le_refl _
  | through =>
    have within := ab.long
    have front := (floor_le a.steps _).mp (Nat.le_refl _)
    have back := (floor_le b.steps _).mp within
    obtain ⟨tail, eq⟩ := ab.prefixOf
    rw [← eq, List.drop_left] at back
    rw [← eq]
    apply (floor_le _ _).mpr
    rw [List.drop_append_of_le_length (cutoff_length _ _)]
    exact fun x mem => (List.mem_append.mp mem).elim (front x) (back x)

theorem Subsumes.trans (ab : Subsumes m a b) (bc : Subsumes m b c) :
    Subsumes m a c :=
  ⟨ab.toCovers.trans bc.toCovers, by rw [← bc.same_cutoff]; exact ab.long⟩

/-- Among prefixes of the same query, any longer prefix than a
subsuming one is also sufficient. -/
theorem Subsumes.between (ac : Subsumes m a c) (ab : Le a b) (bc : Covers b c) :
    Subsumes m a b ∧ Subsumes m b c := by
  have pre := ac.toCovers.chain bc ab
  exact ⟨⟨pre, Nat.le_trans (bc.monotone m) ac.long⟩,
    ⟨bc, Nat.le_trans ac.long pre.prefixOf.length_le⟩⟩

/-- A through-mode summary retains changes to a slice or reference and
changes to the object on the other side as separate observations. -/
theorem crossing {x : Key} (h : handle x = true) (p : ParamPath) (tail : List Key) :
    ¬ Subsumes .through p ⟨p.input, p.steps ++ x :: tail⟩ := by
  intro hit
  have no := (through.mp hit).2 x (by simp)
  simp [h] at no

/-- A summary set denotes every path subsumed by one of its entries. -/
def Includes (m : Mode) (ps : List ParamPath) (p : ParamPath) :=
  ∃ a ∈ ps, Subsumes m a p

/-- Exact semantics of a normalized set, with witnesses retained
from the original input. -/
structure Represents (m : Mode) (src out : List ParamPath) : Prop where
  /-- Every retained member was provided. -/
  origin : ∀ p ∈ out, p ∈ src
  /-- Every original path has a retained representative. -/
  covers : ∀ p ∈ src, Includes m out p

theorem Represents.iff_includes {before after : List ParamPath}
    (ok : Represents m before after) (p : ParamPath) :
    Includes m after p ↔ Includes m before p := by
  constructor
  · rintro ⟨q, member, subsumes⟩
    exact ⟨q, ok.origin _ member, subsumes⟩
  · rintro ⟨q, member, subsumes⟩
    obtain ⟨q', live, same⟩ := ok.covers _ member
    exact ⟨q', live, same.trans subsumes⟩

end Blood.Compiler.Signature
