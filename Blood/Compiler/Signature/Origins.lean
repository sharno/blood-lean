import Blood.Compiler.Signature.Effects

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

/-- The two argument-relative origin classes in the checked graph
schema. Keeping both is necessary when a loan concerns an inner view. -/
structure Origins where
  /-- Borrows of the argument's storage. -/
  storage : List ParamPath
  /-- Forwarded loans held by the argument. -/
  held : List ParamPath
deriving DecidableEq

namespace Origins

/-- Read the storage partition in incoming order. -/
def own : Source → Option ParamPath
  | .storage i xs => some ⟨i, xs⟩
  | .held .. => none

/-- Read the partition of forwarded loans. -/
def loans : Source → Option ParamPath
  | .storage .. => none
  | .held i xs => some ⟨i, xs⟩

/-- Partition one incoming source list. -/
def collect (src : List Source) : Origins := ⟨src.filterMap own, src.filterMap loans⟩

/-- Storage is emitted before the forwarded-loan partition. -/
def emit (ps : Origins) : List Source :=
  ps.storage.map (fun p => .storage p.input p.steps) ++
    ps.held.map (fun p => .held p.input p.steps)

theorem roundtrip (ps : Origins) : collect ps.emit = ps := by
  cases ps
  simp [collect, emit, List.filterMap_map, own, loans, Function.comp_def]

/-- Both the incoming list and a new batch contribute to the result. -/
def add (a b : Origins) : Origins := ⟨a.storage ++ b.storage, a.held ++ b.held⟩

theorem collect_append (a b : List Source) :
    collect (a ++ b) = (collect a).add (collect b) := by simp [collect, add]

/-- Storage promotion happens before the through-mode pass. -/
def clean (ps : Origins) : Origins :=
  let store := Compact.normalize .plain ps.storage
  let loans := Compact.normalize .through (ps.held ++ store.moved)
  ⟨store.kept, loans.kept⟩

/-- A row is in normal form when each partition is canonical in
its own mode. No comparison drops one partition in favor of the other. -/
structure Normal (ps : Origins) : Prop where
  /-- All storage prefixes subsume. -/
  storage : Canonical .plain ps.storage
  /-- A handle crossing starts a new held group. -/
  held : Canonical .through ps.held

theorem normal (ps : Origins) : Normal ps.clean :=
  ⟨(Compact.normalize_ok _ _).canonical, (Compact.normalize_ok _ _).canonical⟩

variable {ps qs : Origins} {p q : ParamPath}

theorem storage_ok (ps : Origins) : Represents .plain ps.storage ps.clean.storage :=
  (Compact.normalize_ok _ _).represents

/-- A discarded storage entry contributes precisely its own path,
before the held pass reduces it in through mode. -/
theorem held_iff (ps : Origins) (q : ParamPath) :
    Includes .through ps.clean.held q ↔ Includes .through ps.held q ∨
      ∃ p ∈ ps.storage, p ∉ ps.clean.storage ∧ Subsumes .through p q := by
  let s := Compact.normalize .plain ps.storage
  have ok := Compact.normalize_ok .plain ps.storage
  rw [show ps.clean.held = (Compact.normalize .through (ps.held ++ s.moved)).kept from rfl,
    (Compact.normalize_ok .through _).represents.iff_includes]
  constructor
  · rintro ⟨x, mem, sub⟩
    rcases List.mem_append.mp mem with old | promoted
    · exact .inl ⟨_, old, sub⟩
    · obtain ⟨src, gone⟩ := (ok.promoted _).mp promoted
      exact .inr ⟨x, src, gone, sub⟩
  · rintro (⟨x, mem, sub⟩ | ⟨x, mem, gone, sub⟩)
    · exact ⟨_, List.mem_append_left _ mem, sub⟩
    · exact ⟨_, List.mem_append_right _ ((ok.promoted _).mpr ⟨mem, gone⟩), sub⟩

/-- Any original held lender remains visible. -/
theorem forward (mem : p ∈ ps.held) : Includes .through ps.clean.held p :=
  (held_iff _ _).mpr (.inl ⟨_, mem, .refl _ _⟩)

/-- The exact origin of a dropped strict extension remains represented
even when its storage is covered by a less specific path. -/
theorem retain (mem : p ∈ ps.storage) :
    p ∈ ps.clean.storage ∨ Includes .through ps.clean.held p := by
  by_cases live : p ∈ ps.clean.storage
  · exact .inl live
  · exact .inr ((held_iff _ _).mpr (.inr ⟨_, mem, live, .refl _ _⟩))

theorem Normal.fixed (ok : Normal ps) : ps.clean = ps := by
  have store := (normal ps).storage.unique ok.storage ((storage_ok _).iff_includes)
  have loans := (normal ps).held.unique ok.held (by
    intro x
    rw [held_iff, store]
    simp
    grind)
  exact (congrArg (fun xs => Origins.mk xs ps.clean.held) store).trans
    (congrArg (Origins.mk ps.storage) loans)

theorem clean_twice (ps : Origins) : ps.clean.clean = ps.clean := (normal _).fixed

/-- The emitted row is unchanged by cleaning it again. -/
theorem fixed (ps : Origins) : (collect ps.clean.emit).clean.emit = ps.clean.emit := by
  rw [roundtrip, clean_twice]

end Origins

end Blood.Compiler.Signature
