import Blood.Compiler.Infer.Zonk.Specification

namespace Blood.Compiler.Infer.Zonk
open Unify (norm norm_fixed Fits Growth Pair Signatures children)

variable {nodes before after : List Ty} {a b : Arena} {x y z r : TypeId}
  {row other : Ty} {v : Var} {o : Origin} {n i j : Nat}
variable {xs ys : List Nat} {p : Pair}

/-- Pairs in the unifier's child order. -/
def pairs (left right : List Nat) : List Pair :=
  List.zipWith (fun i j => ⟨⟨i⟩, ⟨j⟩⟩) left right

theorem paired (equal : xs.length = ys.length) :
    (pairs xs ys).map (fun p => p.left.index) = xs ∧
    (pairs xs ys).map (fun p => p.right.index) = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [pairs]
  | cons i xs ih =>
    cases ys with
    | nil => contradiction
    | cons j ys =>
      obtain ⟨l, r⟩ := ih (ys := ys) (Nat.succ.inj equal)
      exact ⟨congrArg (List.cons i) l, congrArg (List.cons j) r⟩

theorem paired_eq (equal : xs.length = ys.length)
    (same : ∀ p ∈ pairs xs ys, p.left = p.right) : xs = ys := by
  obtain ⟨l, r⟩ := paired equal
  exact l.symm.trans ((List.map_congr_left (fun p mem => congrArg TypeId.index (same p mem))).trans r)

theorem paired_left (equal : xs.length = ys.length) (mem : i ∈ xs) :
    ∃ p ∈ pairs xs ys, p.left.index = i :=
  List.mem_map.mp (by rw [(paired equal).1]; exact mem)

theorem paired_right (equal : xs.length = ys.length) (mem : j ∈ ys) :
    ∃ p ∈ pairs xs ys, p.right.index = j :=
  List.mem_map.mp (by rw [(paired equal).2]; exact mem)

theorem left_mem (equal : xs.length = ys.length) (mem : p ∈ pairs xs ys) :
    p.left.index ∈ xs := by
  rw [← (paired equal).1]
  exact List.mem_map_of_mem mem

end Blood.Compiler.Infer.Zonk
