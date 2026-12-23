import Blood.Compiler.Own.Machine

namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- The input certificate can be checked without trusting any of the
times computed by the implementation. It describes the child lists and
checks the entire path vector, including unreachable entries. -/
structure Valid (d : Table) (f : Forest) : Prop where
  /-- Every key and child list corresponds to the physical vector. -/
  layout : f.embeds d = true
  /-- Prefix invariant on each pair of branches. -/
  shape : f.shaped = true
  /-- Every vector index, exactly once. -/
  dense : (f.ids.map Id.index).Perm (List.range d.length)
  /-- Even the last increment fits in the compiler's u32. -/
  room : 1 + 2 * d.length < 2^32

/-- A decidable version for concrete, exported tables. -/
def validate (d : Table) (f : Forest) : Bool :=
  f.embeds d && f.shaped && (f.ids.map Id.index).isPerm (List.range d.length) &&
    decide (1 + 2 * d.length < 2^32)

theorem validate_iff {d : Table} {f : Forest} : validate d f = true ↔ Valid d f := by
  simp only [validate, Bool.and_eq_true, List.isPerm_iff, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨a, b⟩, c⟩, e⟩ => ⟨a, b, c, e⟩,
    fun ⟨a, b, c, e⟩ => ⟨⟨⟨a, b⟩, c⟩, e⟩⟩

/-- Read out the table in id order, independent of DFS order. -/
def materialize (d : Table) (s : Ledger) : List Row :=
  d.mapIdx fun i cell => ⟨cell.addr, s.stamps ⟨i⟩⟩

/-- Finish the pass. Fail if the exact budget was insufficient, if the
worklist ended early, or if any access or increment failed. -/
def finish (d : Table) (roots : List Id) (before : Id → Stamp) : Option (List Row) := do
  let out ← Machine.run d (2 * d.length) ⟨.roots roots, ⟨1, before⟩⟩
  guard (out.work = .roots [])
  return materialize d out.marks

namespace Valid

variable {d : Table} {f : Forest} {before : Id → Stamp} {out : List Row}

theorem nodup (ok : Valid d f) : f.ids.Nodup :=
  List.Pairwise.of_map Id.index (fun _ _ ne eq => ne (congrArg Id.index eq))
    (ok.dense.nodup_iff.mpr List.nodup_range)

theorem ticks (ok : Valid d f) : f.ticks = 2 * d.length := by
  have h := ok.dense.length_eq
  simp only [Forest.ids, List.length_map, List.length_range] at h
  rw [f.ticks_eq, h]

theorem terminates (ok : Valid d f) (prior : Id → Stamp) :
    Machine.run d (2 * d.length) ⟨.roots f.roots, ⟨1, prior⟩⟩ =
      some ⟨.roots [], f.walk ⟨1, prior⟩⟩ := by
  rw [← ok.ticks, Machine.executes ok.layout (s := ⟨1, prior⟩) (w := .roots f.roots)
    rfl (by rw [ok.ticks]; exact ok.room)]
  simp [Work.advance]

theorem completes (ok : Valid d f) (prior : Id → Stamp) :
    finish d f.roots prior = some (materialize d (f.walk ⟨1, prior⟩)) := by
  simp [finish, ok.terminates prior, guard]

theorem visit (ok : Valid d f) {i : Nat} (within : i < d.length) :
    ∃ v ∈ f.number 1, v.node.id = ⟨i⟩ := by
  have found := ok.dense.mem_iff.mpr (List.mem_range.mpr within)
  obtain ⟨k, entry, rfl⟩ := List.mem_map.mp found
  obtain ⟨n, existsAt, rfl⟩ := List.mem_map.mp entry
  obtain ⟨v, visited, rfl⟩ := Forest.numbered existsAt 1
  exact ⟨v, visited, rfl⟩

theorem stored {n : Node} (layout : f.embeds d = true) (member : n ∈ f.nodes) :
    ∃ children, d[n.id.index]? = some ⟨n.addr, children⟩ := by
  induction f with
  | nil => cases member
  | cons m sub rest ih il =>
    obtain ⟨read, subLayout, restLayout⟩ := Forest.embeds_cons.mp layout
    simp only [Forest.nodes, List.mem_cons, List.mem_append] at member
    rcases member with rfl | inner | later
    · exact ⟨_, read⟩
    · exact ih subLayout inner
    · exact il restLayout later

/-- Relate any lookup in the finished vector to its preexisting address
and to the visit carrying its two exact write times. -/
theorem lookup (ok : Valid d f) (success : finish d f.roots before = some out)
    {i : Nat} {c : Cell} (found : d[i]? = some c) :
    ∃ v ∈ f.number 1, v.node = ⟨⟨i⟩, c.addr⟩ ∧ out[i]? = some v.row := by
  obtain ⟨v, h, key⟩ := ok.visit (List.getElem?_eq_some_iff.mp found).choose
  obtain ⟨children, row⟩ := stored ok.layout (Forest.visited h)
  rw [key, found] at row
  cases row
  rw [ok.completes] at success
  cases success
  have write := Forest.walk_exact ok.nodup ⟨1, before⟩ h
  rw [key] at write
  refine ⟨v, h, ?_, ?_⟩
  · rw [← key]
  · simp only [materialize, List.getElem?_mapIdx, found, Option.map_some, write, Visit.row]

end Valid

end Blood.Compiler.Own
