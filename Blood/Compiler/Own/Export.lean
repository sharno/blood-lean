import Blood.Compiler.Own.Table

/-! A certificate reader for actual OwnPathTree data. Reconstruction
gets no prefix facts from the bridge. It can be wrong or fail, but a
successful validation checks every node and every recorded timestamp. -/
namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- The CFG's association of a concrete place with an erased path. -/
structure Binding where
  /-- Full place, including index registers. -/
  place : Place
  /-- Index into the CFG's paths vector. -/
  path : Nat
deriving DecidableEq

/-- Path data extracted from one CheckedBody. The stamps are outputs,
independent of the immutable inputs used to reconstruct the traversal. -/
structure Export where
  /-- Address and child vector of each path. -/
  cells : Table
  /-- Start order. -/
  roots : List Id
  /-- Times in the checked body. -/
  times : List Stamp
  /-- CFG paths before check_body_full can materialize additional places. -/
  initial : List Address
  /-- Checked graph's entire paths vector. -/
  cfg : List Address
  /-- Translation into the ownership index space. -/
  mapping : List Id
  /-- Checked graph's entire places vector. -/
  bindings : List Binding
deriving DecidableEq

namespace Export

/-- Try the child lists in their stored order. Acyclic tables never
need more nesting than the number of cells. -/
def reconstruct (d : Table) : Nat → List Id → Option Forest
  | 0, [] => some .nil
  | 0, _ :: _ => none
  | fuel+1, ids => ids.foldrM (fun i rest => do
      let cell ← d[i.index]?
      let sub ← reconstruct d fuel cell.children
      return .cons ⟨i, cell.addr⟩ sub rest) .nil

/-- A total seed for the mutable time columns. -/
def blank : Id → Stamp := fun _ => ⟨0, 0⟩

/-- Replay the two writes per cell and check the raw vector of output
times, without using the compiler's own interval comparison. -/
def replay (e : Export) : Option (List Row) := finish e.cells e.roots blank

/-- Check all erased paths, including those not referenced by a PlaceId. -/
def translated (e : Export) : Bool :=
  e.mapping.map (fun i => e.cells[i.index]?.map Cell.addr) == e.cfg.map some

/-- A separate check for every concrete place, including aliases. -/
def indexed (e : Export) : Bool :=
  e.bindings.all fun b => e.cfg[b.path]? == some (address b.place)

/-- All checks are executable and reject missing data. -/
def check (e : Export) : Bool :=
  (reconstruct e.cells e.cells.length e.roots).any (fun f =>
    f.roots == e.roots && validate e.cells f) &&
  e.translated && e.indexed && e.replay.any (fun out => out.map Row.stamp == e.times)

/-- A successful check gives a valid layout plus an exact match with all
the times and addresses emitted by the real ownership pass. -/
structure Checked (e : Export) : Prop where
  /-- The physical edges form a well-shaped prefix forest. -/
  layout : ∃ f, f.roots = e.roots ∧ Valid e.cells f
  /-- All timestamps agree. -/
  exactTimes : ∃ out, e.replay = some out ∧ out.map Row.stamp = e.times
  /-- Every CFG path is represented, with the same root and steps. -/
  same : e.translated = true
  /-- Index erasure commutes with path lookup. -/
  erased : e.indexed = true

variable {e : Export}

theorem sound (ok : e.check = true) : e.Checked := by
  simp only [check, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, validate_iff] at ok
  obtain ⟨⟨⟨⟨f, _, roots, layout⟩, same⟩, indices⟩, times⟩ := ok
  exact ⟨⟨f, roots, layout⟩, times, same, indices⟩

theorem Checked.path (ok : e.Checked) {k : Nat} {addr : Address} (get : e.cfg[k]? = some addr) :
    ∃ i c, e.mapping[k]? = some i ∧ e.cells[i.index]? = some c ∧ c.addr = addr := by
  have h := congrArg (fun xs => xs[k]?) (beq_iff_eq.mp ok.same)
  simp only [List.getElem?_map, get, Option.map_some, Option.map_eq_some_iff] at h
  obtain ⟨i, found, c, read, eq⟩ := h
  exact ⟨i, c, found, read, eq⟩

/-- Each concrete place maps via its CFG id to the correct ownership key. -/
theorem Checked.binding (ok : e.Checked) {x : Binding} (mem : x ∈ e.bindings) :
    ∃ i c, e.mapping[x.path]? = some i ∧ e.cells[i.index]? = some c ∧
      c.addr = address x.place :=
  ok.path (beq_iff_eq.mp (List.all_eq_true.mp ok.erased _ mem))

end Export

end Blood.Compiler.Own
