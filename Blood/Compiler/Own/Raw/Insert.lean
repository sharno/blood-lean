import Blood.Compiler.Own.Raw.State

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

namespace State

/-- The compiler's root_opt operation observes MAX in a gap or beyond
the current vector. -/
def rootOpt (s : State) (r : Root) := decode (s.slots.get (base r))

/-- Convert the prospective path index to a 32-bit stored ordinal. -/
def raw (s : State) : UInt32 := UInt32.ofNat s.paths.length

/-- Newly formed OwnPathId, observing the raw word representation. -/
def freshId (s : State) : Id := ⟨s.raw.toNat⟩

/-- Full root initialization on the miss branch. -/
def addRoot (s : State) (r : Root) : State :=
  { s with
    paths := s.paths ++ [Path.fresh r]
    lists := s.lists ++ [[]]
    slots := s.slots.set (base r) s.raw
    roots := s.roots ++ [s.freshId] }

/-- Both branches of root interning. -/
def root (s : State) (r : Root) : Answer :=
  match s.rootOpt r with
  | some id => ⟨s, id⟩
  | none => ⟨s.addRoot r, s.freshId⟩

/-- Append the new path, append its empty child vector, insert the
map entry, then append the id to the parent's existing child list.
This last access is checked against the extended list vector. -/
def addChild (s : State) (up : Id) (p : Path) (x : Key) : Option State := do
  let paths := s.paths ++ [p.extend up x]
  let lists := s.lists ++ [[]]
  let children := putEdge s.children ⟨up, x⟩ s.freshId
  let prior ← lists[up.index]?
  return { s with paths, children, lists := lists.set up.index (prior ++ [s.freshId]) }

/-- Child lookup with partial reads in the miss branch. -/
def child (s : State) (up : Id) (x : Key) : Option Answer := do
  match s.children ⟨up, x⟩ with
  | some id => return ⟨s, id⟩
  | none =>
    let p ← s.paths[up.index]?
    let after ← s.addChild up p x
    return ⟨after, s.freshId⟩

/-- The strict bound excludes the unused root word even on a miss. -/
def Room (s : State) := s.paths.length < 2^32 - 1

variable {s : State} {r : Root} {up : Id} {x : Key}

theorem Room.id_eq (room : s.Room) (align : s.Aligned) :
    s.freshId = nextId s.pool.cells := by
  rw [freshId, raw, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by unfold Room at room; omega),
    nextId, pool_length align]

theorem Room.get_root (room : s.Room) (align : s.Aligned) (r : Root) :
    (s.addRoot r).lookup =
      Intern.insert s.lookup (.root (base r)) (nextId s.pool.cells) := by
  funext q
  cases q with
  | root b =>
    simp only [lookup, addRoot, Slots.get_set, Intern.insert, Request.root.injEq]
    split
    · rw [raw, decode_ofNat room, nextId, pool_length align]
    · rfl
  | child => simp [lookup, Intern.insert, addRoot]

/-- Erasure of the two sparse vectors and arena slot commutes with
root interning. No assumptions on the order of incoming root ordinals. -/
theorem root_refines (room : s.Room) (align : s.Aligned) (r : Root) :
    (s.root r).found = s.pool.root r := by
  have index : s.pool.lookup (.root (base r)) = s.rootOpt r := rfl
  rw [Pool.root]
  dsimp only
  rw [index, root]
  cases s.rootOpt r with
  | some => rfl
  | none =>
    have table : (s.addRoot r).pool =
        ⟨s.pool.cells ++ [⟨⟨r, []⟩, []⟩], s.pool.roots ++ [nextId s.pool.cells],
         Intern.insert s.lookup (.root (base r)) (nextId s.pool.cells)⟩ := by
      rw [pool, room.get_root align]
      simp only [addRoot, List.zipWith_append align, room.id_eq align]
      rfl
    simp only [Answer.found, table, room.id_eq align]
    rfl

/-- Construction maintains lockstep column lengths and path flags. -/
theorem root_meta (align : s.Aligned) (good : s.Accurate) (r : Root) :
    (s.root r).state.Aligned ∧ (s.root r).state.Accurate ∧
      (s.root r).state.mapping = s.mapping := by
  rw [root]
  cases s.rootOpt r with
  | some => exact ⟨align, good, rfl⟩
  | none =>
    refine ⟨by simpa [Aligned, addRoot] using align, ?_, rfl⟩
    intro p member
    simp [addRoot] at member
    rcases member with old | rfl
    · exact good _ old
    · exact Path.fresh_accurate _

end State
end Blood.Compiler.Own.Raw
