import Blood.Compiler.Infer.Fresh.Ready
import Blood.Compiler.Infer.Unify.Growth

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}
open Unify (Growth norm norm_hit)

theorem resolves_self (cols : Aligned a) :
    Resolves (nodes ++ [node a]) (publish a o k (typeId nodes)) (typeId nodes) (typeId nodes) :=
  .unbound (v := variableId a) List.getElem?_concat_length (.here root) List.getElem?_concat_length
    (canonical cols) List.getElem?_concat_length

theorem resolves {x y : TypeId} (prior : Resolves nodes a x y) :
    Resolves (nodes ++ [node a]) (publish a o k t) x y := by
  cases prior with
  | concrete hit head => exact .concrete (carry hit _) head
  | unbound hit chain slot name back =>
    exact .unbound (carry hit _) (path chain) (carry slot _) (carry name _) (carry back _)
  | bound hit chain slot target head =>
    exact .bound (carry hit _) (path chain) (carry slot _) (carry target _) head

/-- The new name resolves to itself, which is also how the resolver
treated its (previously missing) ID. Hence even dangling child references
do not invalidate any equation already solved by unification. -/
theorem grow_one {row : Ty} {b : Arena} (old : Ready nodes a)
    (new : Ready (nodes ++ [row]) b)
    (prior : ∀ {x y}, Resolves nodes a x y → Resolves (nodes ++ [row]) b x y)
    (self : Resolves (nodes ++ [row]) b (typeId nodes) (typeId nodes)) :
    Growth nodes (nodes ++ [row]) a b := by
  refine ⟨fun hit => carry hit _, ?_⟩
  intro x
  rcases Nat.lt_trichotomy x.index nodes.length with inside | eq | outside
  · obtain ⟨y, found⟩ := old.total inside
    exact (norm_hit new (prior found)).trans (norm_hit old found).symm
  · have same : x = typeId nodes := by cases x; exact congrArg TypeId.mk eq
    subst x
    rw [norm_hit new self]
    exact congrArg Prod.fst (a.resolve_missing (nodes := nodes) (id := typeId nodes)
      (Nat.le_refl _)).symm
  · have long : (nodes ++ [row]).length ≤ x.index := by
      rw [List.length_append, List.length_singleton]
      exact outside
    rw [norm, norm, Arena.resolve_missing _ long, Arena.resolve_missing _ (Nat.le_of_lt outside)]

theorem growth (old : Ready nodes a) (cols : Aligned a) :
    Growth nodes (nodes ++ [node a]) a (publish a o k (typeId nodes)) :=
  grow_one old (ready old cols) resolves (resolves_self cols)

end Blood.Compiler.Infer.Fresh
