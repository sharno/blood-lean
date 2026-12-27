import Blood.Compiler.Infer.Intern.Correct
import Blood.Compiler.Infer.Fresh.Source.Execute

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}
open Fresh.Source (Unsupported Interner)
open Occurs (State)

variable {ix : Storage} {s : State}

/-- Specialization of signature interning for a fresh variable. Only
arrays, tuples and SIMD rows reach the aggregate size computation.
Other calls lie outside this specialization. -/
def variableRow (hash : Hash) : Interner Storage := fun nodes ix row => do
  let _ ← variableOf row
  if 2^32 ≤ nodes.length then return (.error .malformed, nodes, ix)
  let out ← borrow hash nodes ix row
  return (.ok out.id, out.nodes, out.index)

/-- Every fresh request is a miss, for arbitrary prior collisions,
duplicates, unindexed suffixes and externally shrunk tables. -/
theorem append (ready : Ready nodes s.arena) (space : nodes.length < 2^32)
    (attached : Attached hash nodes ix) :
    ∃ jx, variableRow hash nodes ix (Fresh.node s.arena) =
      some (.ok (Fresh.typeId nodes), nodes ++ [Fresh.node s.arena], jx) ∧
      Attached hash (nodes ++ [Fresh.node s.arena]) jx := by
  obtain ⟨⟨id, ns, jx⟩, ran, proof⟩ := borrow_correct space attached (Fresh.node s.arena)
  have result := proof.result
  rw [expected, linear_none.mpr (Fresh.absent ready)] at result
  cases result
  refine ⟨_, ?_, proof.ready⟩
  have shape : variableOf (Fresh.node s.arena) = some (Fresh.variableId s.arena) := rfl
  simp [variableRow, shape, Nat.not_le_of_gt space, ran, Fresh.typeId]

theorem full (hash : Hash) (a : Arena) (ix : Storage) (noSpace : 2^32 ≤ nodes.length) :
    variableRow hash nodes ix (Fresh.node a) = some (.error .malformed, nodes, ix) := by
  have shape : variableOf (Fresh.node a) = some (Fresh.variableId a) := rfl
  simp [variableRow, shape, noSpace]

end Blood.Compiler.Infer.Intern
