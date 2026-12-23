import Blood.Compiler.Own.Path

namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- Each visit refers to an existing entry in the path vector. -/
structure Node where
  /-- Original path table number. -/
  id : Id
  /-- Stored address. -/
  addr : Address
deriving DecidableEq

/-- First child and remaining siblings. The order of both lists is
significant for the exact stamps, but not the prefix relation. -/
inductive Forest where
  /-- Empty list of roots or children. -/
  | nil
  /-- A top-level node, its children and the remaining forest. -/
  | cons (head : Node) (children siblings : Forest)
deriving DecidableEq

/-- Entry of the depth-first enumeration. -/
structure Visit where
  /-- The vertex being numbered. -/
  node : Node
  /-- Both clock readings at this vertex. -/
  stamp : Stamp
deriving DecidableEq

/-- The part written back to the path vector at a specific id. -/
def Visit.row (v : Visit) : Row := ⟨v.node.addr, v.stamp⟩

namespace Forest

/-- Immediate roots of the forest. -/
def roots : Forest → List Id
  | .nil => []
  | .cons n _ rest => n.id :: rest.roots

/-- Full preorder with no times. -/
def nodes : Forest → List Node
  | .nil => []
  | .cons n sub rest => n :: (sub.nodes ++ rest.nodes)

/-- Clock increments, one on entry and one on exit per path. -/
def ticks : Forest → Nat
  | .nil => 0
  | .cons _ sub rest => sub.ticks + 2 + rest.ticks

/-- The exact intervals before materialization into the dense path table. -/
def number : Forest → Nat → List Visit
  | .nil, _ => []
  | .cons n sub rest, time =>
    ⟨n, ⟨time, time + 1 + sub.ticks⟩⟩ ::
    (sub.number (time + 1) ++ rest.number (time + 1 + sub.ticks + 1))

/-- Check the logical shape independently of the clock. A later tree
cannot descend from the current root, nor be its ancestor. -/
def shaped : Forest → Bool
  | .nil => true
  | .cons n sub rest =>
    sub.shaped && rest.shaped &&
      sub.nodes.all (fun x => decide (n.addr.Above x.addr)) &&
      rest.nodes.all (fun y => decide (n.addr.Incomparable y.addr))

variable {tree sub rest : Forest} {n : Node} {time : Nat} {v : Visit}

theorem shaped_cons : (cons n sub rest).shaped = true ↔
    sub.shaped = true ∧ rest.shaped = true ∧
    (∀ x ∈ sub.nodes, n.addr.Above x.addr) ∧ (∀ y ∈ rest.nodes, n.addr.Incomparable y.addr) := by
  simp [shaped, List.all_eq_true, and_assoc]

theorem ticks_eq (f : Forest) : f.ticks = 2 * f.nodes.length := by
  induction f with
  | nil => rfl
  | cons n sub rest ih il =>
    simp only [ticks, nodes, List.length_cons, List.length_append, ih, il]
    omega

theorem number_nodes (f : Forest) (time : Nat) : (f.number time).map Visit.node = f.nodes := by
  induction f generalizing time with
  | nil => rfl
  | cons n sub rest ih il => simp [number, nodes, ih, il]

theorem visited (h : v ∈ tree.number time) : v.node ∈ tree.nodes := by
  rw [← number_nodes tree time]
  exact List.mem_map_of_mem h

theorem numbered {node : Node} (mem : node ∈ tree.nodes) (time : Nat) :
    ∃ row ∈ tree.number time, row.node = node := by
  rw [← number_nodes tree time] at mem
  exact List.mem_map.mp mem

/-- Both clocks fall inside the traversal of this forest. -/
theorem bounds (h : v ∈ tree.number time) :
    time ≤ v.stamp.enter ∧ v.stamp.enter < v.stamp.leave ∧ v.stamp.leave < time + tree.ticks := by
  induction tree generalizing time with
  | nil => cases h
  | cons n sub rest ih il =>
    rw [ticks]
    simp only [number, List.mem_cons, List.mem_append] at h
    rcases h with rfl | inner | later
    · simp; omega
    · have := ih inner
      omega
    · have := il later
      omega

end Forest

end Blood.Compiler.Own
