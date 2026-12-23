import Blood.Compiler.Infer.Occurs.Scratch
import Blood.Compiler.Infer.Resolve.Fixed
import Blood.Compiler.Dataflow.Reachability

namespace Blood.Compiler.Infer.Occurs
open Dataflow (Search)

/-- The graph at entry, before any parent pointers are compressed.
The needle is a variable representative. -/
structure Graph where
  /-- The body type arena. -/
  nodes : List Ty
  /-- Stable view of the equivalence classes. -/
  base : Arena
  /-- Representative the search is looking for. -/
  needle : Var

namespace Graph

/-- Each pending id is first resolved, then keyed by the resulting row. -/
def key (g : Graph) (t : TypeId) : Nat := (g.base.resolve g.nodes t).1.index

/-- All references remain in source order, including repeated edges. -/
def children (g : Graph) (k : Nat) : List TypeId :=
  match g.nodes[k]? with
  | none => []
  | some node => node.children.map TypeId.mk

/-- Only a variable whose class is the needle can end a successful search. -/
def matchesAt (g : Graph) (k : Nat) : Bool :=
  match g.nodes[k]?.bind variableOf with
  | none => false
  | some v => decide ((g.base.lookup v).1 = g.needle)

/-- Edges of the type graph after resolving each head. -/
def search (g : Graph) (t : TypeId) : Search TypeId := ⟨t, fun x => g.children (g.key x)⟩

/-- The occurs predicate has no work queue, visited stamps or fuel. -/
def Contains (g : Graph) (t : TypeId) : Prop :=
  ∃ x, (g.search t).Reaches x ∧ g.matchesAt (g.key x) = true

variable {g : Graph} {t u : TypeId} {k : Nat}

theorem missing (outside : g.nodes.length ≤ k) :
    g.children k = [] ∧ g.matchesAt k = false := by
  simp [children, matchesAt, List.getElem?_eq_none outside]

theorem start (hit : g.matchesAt (g.key t) = true) : g.Contains t :=
  ⟨t, .start, hit⟩

theorem leaf (none : g.children (g.key t) = []) :
    g.Contains t ↔ g.matchesAt (g.key t) = true := by
  refine ⟨?_, start⟩
  rintro ⟨x, path, hit⟩
  have same : x = t := by
    clear hit
    induction path with
    | start => rfl
    | edge _ step ih => simp [search, ih, none] at step
  exact same ▸ hit

/-- Replacing the initial type by its resolved head leaves all goals
and successors identical, even in a cyclic graph. -/
theorem congr (same : g.key t = g.key u) : g.Contains t ↔ g.Contains u := by
  suffices one : ∀ {x y}, g.key x = g.key y → g.Contains x → g.Contains y from
    ⟨one same, one same.symm⟩
  rintro x y equal ⟨z, path, hit⟩
  have lift : ∃ w, (g.search y).Reaches w ∧ g.key z = g.key w := by
    clear hit
    induction path with
    | start => exact ⟨y, .start, equal⟩
    | @edge p q _ step ih =>
      obtain ⟨prev, old, eq⟩ := ih
      change q ∈ g.children (g.key p) at step
      rw [eq] at step
      exact ⟨q, .edge old step, rfl⟩
  obtain ⟨w, reached, eq⟩ := lift
  exact ⟨w, reached, eq ▸ hit⟩

/-- Unspent edge count in the first n rows. Each mark removes exactly
one row's outdegree. A zero-degree row needs no special accounting. -/
def cost (g : Graph) (seen : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => g.cost seen n + if seen n then 0 else (g.children n).length

/-- All potential future child pushes, including those in unreachable rows. -/
def remaining (g : Graph) (s : Scratch) : Nat := g.cost s.visited g.nodes.length

/-- Space and time bound, with one entry for the initial id. -/
def capacity (g : Graph) : Nat := 1 + g.cost (fun _ => false) g.nodes.length

theorem fresh_cost {s : Scratch} (valid : s.Valid) (g : Graph) (t : TypeId) :
    g.remaining (s.start g.nodes.length t) + 1 = g.capacity := by
  unfold remaining capacity
  rw [show (s.start g.nodes.length t).visited = (fun _ => false) from
    funext (valid.unseen _ _), Nat.add_comm]

private theorem cost_mark (g : Graph) (s : Scratch) (hk : k < s.seen.length)
    (new : s.visited k = false) (n : Nat) :
    g.cost (s.mark k).visited n + (if k < n then (g.children k).length else 0) =
      g.cost s.visited n := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    rw [cost, cost, Scratch.visited_mark s hk]
    by_cases eq : k = n
    · subst k
      simp [new] at ih ⊢
      omega
    · have step : k < n+1 ↔ k < n := by omega
      simp only [eq, decide_false, Bool.false_or, step]
      omega

theorem spend {s : Scratch} (inRange : k < g.nodes.length) (large : g.nodes.length ≤ s.seen.length)
    (new : s.visited k = false) :
    g.remaining (s.mark k) + (g.children k).length = g.remaining s := by
  simpa only [remaining, inRange, ↓reduceIte] using
    g.cost_mark s (Nat.lt_of_lt_of_le inRange large) new g.nodes.length

end Graph
end Blood.Compiler.Infer.Occurs
