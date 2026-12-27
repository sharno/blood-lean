import Blood.Compiler.Infer.Unify.Growth
import Blood.Compiler.Types.Children

/-! Finalization relates a frozen input to a possibly larger table.
The specification has no memo, fuel, implementation of interning,
or trace of which child was visited more than once. -/
namespace Blood.Compiler.Infer.Zonk
open Unify (norm children)

/-- No inference row occurs anywhere beneath this physical ID.
A missing child or a cyclic reference cannot produce this finite tree. -/
inductive Closed (nodes : List Ty) : TypeId → Prop where
  /-- The original row and all its physical children are concrete. -/
  | node {x : TypeId} {row : Ty} (hit : nodes[x.index]? = some row)
      (head : variableOf row = none)
      (all : ∀ i ∈ row.children, Closed nodes ⟨i⟩) : Closed nodes x

/-- Every variable beneath the input can be eliminated by following
the existing substitutions. The original table need not contain a
closed version of any of these rows. -/
inductive Solved (nodes : List Ty) (a : Arena) : TypeId → Prop where
  /-- Follow the binding at each step before checking the children. -/
  | node {x : TypeId} {row : Ty} (hit : nodes[(norm nodes a x).index]? = some row)
      (head : variableOf row = none)
      (all : ∀ i ∈ row.children, Solved nodes a ⟨i⟩) : Solved nodes a x

/-- The first unresolved representative in depth-first, source-child
order. The witness records why every earlier sibling was skipped. -/
inductive Blocked (nodes : List Ty) (a : Arena) : TypeId → Var → Prop where
  /-- Resolution found the canonical row of an unbound class. -/
  | root {x : TypeId} {v : Var} {o : Origin} {k : Constraint}
      (hit : nodes[(norm nodes a x).index]? = some (.infer v.index))
      (free : a.table.rows.slots[v.index]? = some (.unbound o k)) : Blocked nodes a x v
  /-- Earlier children close, then this child reports the first failure. -/
  | child {x : TypeId} {row : Ty} {v : Var} {before after : List Nat} {i : Nat}
      (hit : nodes[(norm nodes a x).index]? = some row)
      (head : variableOf row = none)
      (order : row.children = before ++ i :: after)
      (earlier : ∀ j ∈ before, Solved nodes a ⟨j⟩)
      (failure : Blocked nodes a ⟨i⟩ v) : Blocked nodes a x v

/-- The output preserves the exact constructor, including the raw
nominal path, binder order, arity and closure failure convention.
An unchanged child vector must keep the original resolved ID, even
if an earlier equal row exists in the table. -/
inductive Image (before : List Ty) (a : Arena) (after : List Ty) : TypeId → TypeId → Prop where
  /-- Substitutions are read in the frozen table. Rebuilt rows and
  their descendants must exist in the output. -/
  | node {x y : TypeId} {l r : Ty}
      (input : before[(norm before a x).index]? = some l) (head : variableOf l = none)
      (output : after[y.index]? = some r) (label : l.layer.label id = r.layer.label id)
      (size : l.children.length = r.children.length)
      (stable : l.children = r.children → y = norm before a x)
      (all : ∀ p ∈ children l r, Image before a after p.left p.right) :
      Image before a after x y

end Blood.Compiler.Infer.Zonk
