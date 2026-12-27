import Blood.Compiler.Infer.Fresh.Correct

/-! Interleaving fresh variables with structural type rows. The head
is concrete, but its children may freely use inference variables. -/
namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}
variable {row : Ty} {x y : TypeId}

/-- A row mentions only types already present. -/
def RefersTo (nodes : List Ty) (row : Ty) : Prop := ∀ i ∈ row.children, i < nodes.length

/-- Inference allows free variables but here we exclude dangling child
IDs. Otherwise filling a missing ID with a parent could create a cycle. -/
def Scoped (nodes : List Ty) : Prop := ∀ row ∈ nodes, RefersTo nodes row

theorem Scoped.append (old : Scoped nodes) (safe : RefersTo nodes row) : Scoped (nodes ++ [row]) := by
  intro t mem i child
  rw [List.length_append, List.length_singleton]
  apply Nat.lt_succ_of_lt
  rcases List.mem_append.mp mem with prior | last
  · exact old t prior i child
  · rw [List.mem_singleton.mp last] at child
    exact safe i child

theorem Scoped.variable (old : Scoped nodes) (a : Arena) : Scoped (nodes ++ [node a]) :=
  old.append (by intro i impossible; contradiction)

namespace ConcreteRow

theorem ready (old : Ready nodes a) (plain : variableOf row = none) : Ready (nodes ++ [row]) a := by
  refine ⟨old.forest, ?_, ?_, ?_⟩
  · intro i u hit
    rcases split_hit hit with prior | ⟨_, eq⟩
    · exact old.variables prior
    · rw [eq] at plain
      contradiction
  · intro u inside
    obtain ⟨z, hit, back⟩ := old.canonical u inside
    exact ⟨z, hit, carry back _⟩
  · intro i t hit
    obtain ⟨z, back, lit⟩ := old.bound hit
    exact ⟨z, carry back _, lit⟩

theorem growth (old : Ready nodes a) (plain : variableOf row = none) :
    Unify.Growth nodes (nodes ++ [row]) a a := by
  refine grow_one old (ready old plain) ?_ (.concrete List.getElem?_concat_length plain)
  intro u w prior
  cases prior with
  | concrete hit head => exact .concrete (carry hit _) head
  | unbound hit chain slot name back =>
    exact .unbound (carry hit _) chain slot name (carry back _)
  | bound hit chain slot target head =>
    exact .bound (carry hit _) chain slot (carry target _) head

theorem edge (inside : y.index < nodes.length) (step : Dependency (nodes ++ [row]) a x y) :
    Dependency nodes a x y := by
  cases step with
  | child hit mem =>
    rw [List.getElem?_append_left inside] at hit
    exact .child hit mem
  | binding hit chain slot =>
    rw [List.getElem?_append_left inside] at hit
    exact .binding hit chain slot

theorem target (old : Ready nodes a) (scope : Scoped nodes) (safe : RefersTo nodes row)
    (step : Dependency (nodes ++ [row]) a x y) : x.index < nodes.length := by
  cases step with
  | child hit mem =>
    rcases split_hit hit with prior | ⟨_, rfl⟩
    · exact scope _ (List.mem_of_getElem? prior) _ mem
    · exact safe _ mem
  | binding _ _ slot =>
    obtain ⟨_, hit, _⟩ := old.bound slot
    exact (List.getElem?_eq_some_iff.mp hit).choose

theorem acyclic (old : Ready nodes a) (scope : Scoped nodes) (safe : RefersTo nodes row)
    (wf : Acyclic nodes a) : Acyclic (nodes ++ [row]) a := by
  have kept (u : TypeId) : u.index < nodes.length → Acc (Dependency (nodes ++ [row]) a) u := by
    induction u using wf.induction with
    | h u ih =>
      intro inside
      exact .intro _ fun v step => ih v (edge inside step) (target old scope safe step)
  exact ⟨fun u => .intro u fun v step => kept v (target old scope safe step)⟩

theorem valid (old : Valid nodes s) (scope : Scoped nodes) (safe : RefersTo nodes row)
    (plain : variableOf row = none) (space : nodes.length < 2^32)
    (queue : 1 + Occurs.edges nodes + row.children.length < 2^64) :
    Valid (nodes ++ [row]) s := by
  refine ⟨⟨⟨ready old.ready plain, old.ranked, old.stamps, acyclic old.ready scope safe old.acyclic⟩,
    ⟨⟨?_, ?_⟩, old.limits.trail⟩, old.clean, old.mark⟩, old.aligned⟩
  · have size := count old.ready
    rw [List.length_append, List.length_singleton]
    omega
  · simpa [Occurs.edges, Nat.add_assoc] using queue

end ConcreteRow
end Blood.Compiler.Infer.Fresh
