import Blood.Compiler.Own.Raw.Replay

namespace Blood.Compiler.Own.Raw
open Overlap (Key)
open Intern (Pool Found Base Request Index Well key base nextId)

/-- A stored up link points strictly backward to a prefix shorter by
one projection. The root tag is inherited without normalization. -/
def Linked (paths : List Path) (i : Nat) (p : Path) : Prop :=
  match p.up with
  | none => p.steps = []
  | some up =>
    up.index < i ∧ ∃ prior x, paths[up.index]? = some prior ∧ p.addr = prior.addr.project x

/-- Physical up links, independent of the cached edge map. -/
def Ordered (ps : List Path) : Prop := ∀ i p, ps[i]? = some p → Linked ps i p

variable {ps : List Path} {p : Path} {s : State} {i : Id} {out : Answer}

theorem Ordered.append (ok : Ordered ps) (new : Linked (ps ++ [p]) ps.length p) :
    Ordered (ps ++ [p]) := by
  intro index item found
  have bound := (List.getElem?_eq_some_iff.mp found).choose
  simp at bound
  by_cases eq : index = ps.length
  · subst index
    rw [List.getElem?_concat_length] at found
    cases found
    exact new
  have lt : index < ps.length := by omega
  rw [List.getElem?_append_left lt] at found
  have old := ok _ _ found
  unfold Linked at old ⊢
  cases parent : item.up with
  | none => rw [parent] at old; exact old
  | some up =>
    rw [parent] at old
    obtain ⟨earlier, prev, step, read, key⟩ := old
    exact ⟨earlier, prev, step, (List.getElem?_append_left (Nat.lt_trans earlier lt)).trans read, key⟩

theorem Ordered.root (ok : Ordered s.paths) (r : Root) : Ordered (s.root r).state.paths := by
  rw [State.root]
  cases s.rootOpt r with
  | some => exact ok
  | none => exact ok.append (p := Path.fresh r) rfl

theorem Ordered.child (ok : Ordered s.paths) {x : Key} (run : s.child i x = some out) :
    Ordered out.state.paths := by
  rw [State.child] at run
  cases hit : s.children ⟨i, x⟩ with
  | some id =>
    rw [hit] at run
    cases run
    exact ok
  | none =>
    simp only [hit, State.addChild, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨parent, read, after, ⟨prior, _, eq⟩, done⟩ := run
    cases eq
    cases done
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    exact ok.append (p := parent.extend i x)
      ⟨bound, parent, x, (List.getElem?_append_left bound).trans read, rfl⟩

theorem Ordered.extend (ok : Ordered s.paths) {xs : List Key} (run : s.extend i xs = some out) :
    Ordered out.state.paths := by
  induction xs generalizing s i with
  | nil => cases run; exact ok
  | cons x xs ih =>
    rw [State.extend, List.foldlM_cons] at run
    obtain ⟨next, hit, tail⟩ := Option.bind_eq_some_iff.mp run
    exact ih (s := next.state) (i := next.id) (ok.child (i := i) hit) tail

theorem Ordered.intern (ok : Ordered s.paths) {a : Address} (run : s.intern a = some out) :
    Ordered out.state.paths :=
  (ok.root a.root).extend (xs := a.steps) (i := (s.root a.root).id) run

theorem Ordered.seed (ok : Ordered s.paths) {xs : List Address} {last : State}
    (run : s.seed xs = some last) : Ordered last.paths := by
  induction xs generalizing s with
  | nil => cases run; exact ok
  | cons a xs ih =>
    rw [State.seed] at run
    obtain ⟨next, read, tail⟩ := Option.bind_eq_some_iff.mp run
    exact ih (s := { next.state with mapping := next.state.mapping ++ [next.id] })
      (ok.intern read) tail

theorem build_ordered {e : Export} {first last : State} (run : build e = some (first, last)) :
    Ordered first.paths ∧ Ordered last.paths := by
  simp only [build, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
  obtain ⟨initial, seed, final, extra, eq⟩ := run
  cases eq
  have none : Ordered State.empty.paths := by simp [Ordered, State.empty]
  exact ⟨none.seed seed, (none.seed seed).seed extra⟩

end Blood.Compiler.Own.Raw
