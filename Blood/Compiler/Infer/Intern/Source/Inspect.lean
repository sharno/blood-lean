import Blood.Compiler.Infer.Intern.Source.Loops

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Alternatives Exit Outcome unbind repeatValue
  repeatWhile resume thenDo dropBindings inject)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n : Nat} {q : Key} {a : Answer} {id : TypeId} {f : Frame}

/-- The second read is reached only if both hashes agree. -/
def check (f : Frame) (q : Key) (id : TypeId) : Option Bool := do
  let h ← f.hashes[id.index]?
  if h = q.hash then
    let row ← f.nodes[id.index]?
    return decide (row = q.node)
  else return false

/-- The three ways to complete one iteration, before deciding which
action the surrounding loop should take. -/
inductive Inspected (f : Frame) (q : Key) (i : Nat) : Decision → Prop where
  /-- No lookup through the candidate columns. -/
  | empty (vacant : f.buckets[i]? = some none) : Inspected f q i (.stop (.gap i))
  /-- Both hash and node match. -/
  | hit {id : TypeId} (cell : f.buckets[i]? = some (some id)) (same : check f q id = some true) :
      Inspected f q i (.stop (.found i id))
  /-- Either the hash or the row is different. -/
  | collision {id : TypeId} (cell : f.buckets[i]? = some (some id)) (diff : check f q id = some false) :
      Inspected f q i .next

theorem checked_read (cell : f.buckets[i]? = some (some id)) (q : Key) :
    f.read q i = (check f q id).map
      (fun ok => if ok then .stop (.found i id) else .next) := by
  cases cached : f.hashes[id.index]? with
  | none => simp [Frame.read, cell, check, cached]
  | some h =>
    by_cases same : h = q.hash
    · cases node : f.nodes[id.index]? with
      | none => simp [Frame.read, cell, check, cached, same, node]
      | some row =>
        by_cases eq : row = q.node <;> simp [Frame.read, cell, check, cached, same, node, eq]
    · simp [Frame.read, cell, check, cached, same]

theorem inspect {d : Decision} (read : f.read q i = some d) : Inspected f q i d := by
  cases cell : f.buckets[i]? with
  | none => simp [Frame.read, cell] at read
  | some entry =>
    cases entry with
    | none =>
      rw [gap_read cell] at read
      cases read
      exact .empty cell
    | some id =>
      rw [checked_read cell] at read
      obtain ⟨result, found, rfl⟩ := Option.map_eq_some_iff.mp read
      cases result with
      | false => exact .collision cell found
      | true => exact .hit cell found

/-- Splitting a completed visit never assumes that an unsuccessful
physical read would behave as an empty bucket. -/
theorem walk_cases (ran : f.walk q (n+1) i = some a) :
    Inspected f q i (.stop a) ∨
      Inspected f q i .next ∧ f.walk q n (mask f.buckets.length (i+1)) = some a := by
  cases h : f.read q i with
  | none => simp [Frame.walk, h] at ran
  | some d =>
    cases d with
    | stop hit =>
      rw [stop h] at ran
      cases ran
      exact .inl (inspect h)
    | next => exact .inr ⟨inspect h, (Intern.next h n).symm.trans ran⟩

end Blood.Compiler.Infer.Intern.Source
