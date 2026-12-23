import Blood.Compiler.Own.Raw.Links

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

/-- The facts used by read-only flow queries after construction.
The edge map is exact, and the physical up links are ordered. -/
structure Ready (s : State) : Prop where
  /-- Both columns in the ownership tree agree on the number of paths. -/
  aligned : s.Aligned
  /-- No duplicate path keys. Every stored projection has a stored prefix. -/
  index : Intern.Indexed s.pool.cells s.lookup
  /-- Parent paths are strictly earlier and one projection shorter. -/
  ordered : Raw.Ordered s.paths

/-- A read-only walk, with a missing edge distinct from an empty suffix. -/
def follow (s : State) (i : Id) (xs : List Key) : Option Id :=
  xs.foldlM (fun parent step => s.children ⟨parent, step⟩) i

/-- A formal parameter starts at a local root. -/
def locate (s : State) (input : Nat) (xs : List Key) : Option Id :=
  (s.rootOpt (.local input)).bind fun i => follow s i xs

variable {s : State} {i j : Id} {a : PathKey} {p : Raw.Path}

theorem Ready.row (ok : Ready s) (read : s.paths[i.index]? = some p) :
    atId s.pool.cells i = some (key p.addr) := by
  have bound : i.index < s.lists.length := by
    rw [← show s.paths.length = s.lists.length from ok.aligned]
    exact (List.getElem?_eq_some_iff.mp read).choose
  simp [atId, State.pool, List.getElem?_zipWith, read, List.getElem?_eq_getElem bound, State.cell]

theorem physical (hit : atId s.pool.cells i = some a) :
    ∃ p, s.paths[i.index]? = some p ∧ key p.addr = a := by
  obtain ⟨c, get, rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨p, _, read, _, rfl⟩ := State.columns (s := s) (up := i) get
  exact ⟨p, read, rfl⟩

theorem Ready.root (ok : Ready s) (r : Root) :
    s.rootOpt r = some i ↔ atId s.pool.cells i = some ⟨base r, []⟩ := by
  rw [show s.rootOpt r = s.lookup (.root (base r)) from rfl, ok.index.exactIndex]
  simp [Intern.Request.target]

theorem Ready.child (ok : Ready s) (hit : atId s.pool.cells i = some a) (x : Key) :
    s.children ⟨i, x⟩ = some j ↔ atId s.pool.cells j = some (a.child x) := by
  rw [show s.children ⟨i, x⟩ = s.lookup (.child i x) from rfl, ok.index.exactIndex]
  simp [Intern.Request.target, hit]

theorem follow_snoc (s : State) (i : Id) (xs : List Key) (x : Key) :
    follow s i (xs ++ [x]) = (follow s i xs).bind (fun j => s.children ⟨j, x⟩) := by
  rw [follow, List.foldlM_append]
  simp [follow]

/-- A walk from an optional slot accounts for the missing-root
case as well as a missing projection. -/
theorem Ready.walk (ok : Ready s) {first : Option Id}
    (start : ∀ j, first = some j ↔ atId s.pool.cells j = some a) (xs : List Key) :
    (first.bind fun i => follow s i xs) = some j ↔
      atId s.pool.cells j = some (a.extend xs) := by
  suffices ∀ ys : List Key, (first.bind fun i => follow s i ys.reverse) = some j ↔
      atId s.pool.cells j = some (a.extend ys.reverse) by
    simpa using this xs.reverse
  intro ys
  induction ys generalizing j with
  | nil => simpa [follow, PathKey.extend] using start j
  | cons x ys ih =>
    rw [List.reverse_cons, show a.extend (ys.reverse ++ [x]) = (a.extend ys.reverse).child x by
      simp [PathKey.extend, PathKey.child]]
    rw [show (first.bind fun i => follow s i (ys.reverse ++ [x])) =
        (first.bind fun i => follow s i ys.reverse).bind fun k => s.children ⟨k, x⟩ by
      simp [follow_snoc, Option.bind_assoc], Option.bind_eq_some_iff]
    constructor
    · rintro ⟨parent, got, c⟩
      exact (ok.child (ih.mp got) x).mp c
    · intro get
      obtain ⟨parent, got⟩ := ok.index.closed get
      exact ⟨parent, ih.mpr got, (ok.child got x).mpr get⟩

/-- The walk succeeds exactly for stored keys, including prefixes
that were allocated only to reach deeper requests. -/
theorem Ready.follow_exact (ok : Ready s) (hit : atId s.pool.cells i = some a) (xs : List Key) :
    follow s i xs = some j ↔ atId s.pool.cells j = some (a.extend xs) := by
  apply ok.walk (first := some i) (a := a) _ xs
  intro k
  exact ⟨fun h => Option.some.inj h ▸ hit, fun h => congrArg some (ok.index.unique hit h)⟩

theorem Ready.locate_exact (ok : Ready s) (input : Nat) (xs : List Key) :
    locate s input xs = some i ↔ atId s.pool.cells i = some ⟨.local input, xs⟩ :=
  ok.walk (a := ⟨.local input, []⟩) (first := s.rootOpt (.local input))
    (fun _ => ok.root (.local input)) xs

end Blood.Compiler.Own.Flow
