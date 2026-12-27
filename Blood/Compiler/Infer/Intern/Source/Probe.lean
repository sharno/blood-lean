import Blood.Compiler.Infer.Intern.Source.Inspect

namespace Blood.Compiler.Infer.Intern.Source.Probe
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Alternatives Exit Outcome unbind repeatValue
  repeatWhile resume thenDo dropBindings inject)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n : Nat} {q : Key} {a : Answer} {id : TypeId} {f : Frame}
variable {count fuel : Nat}

/-- The indexed count is passed intact and is never consulted. -/
def env (f : Frame) (q : Key) (count i : Nat) : Environment Value locals :=
  (i, f.buckets.length - 1, f.nodes, ⟨f.hashes, f.buckets, count⟩, q.node, q.hash, ())

theorem test_eq (lib : Library) (f : Frame) (q : Key) (count i : Nat) (id : TypeId) :
    test.eval (meaning lib) (id.index, id, env f q count i) = check f q id := by
  simp [test, matchesKey, env, Prove.Source.Typed.Term.eval, meaning, read, ref,
    Prove.Source.resolve, Ref.get, check, Option.bind_assoc]
  congr 1
  funext x
  by_cases eq : x = q.hash <;> simp [eq]

/-- With an occupied bucket the matched candidate and widened ID
disappear when the arm exits, preserving any update of slot. -/
theorem candidate (lib : Library) (q : Key) (count fuel : Nat)
    (cell : f.buckets[i]? = some (some id)) :
    body.run (runtime lib) fuel (env f q count i) =
      unbind (unbind (collision.run (runtime lib) fuel (id.index, id, env f q count i))) := by
  have readSlot : ((.two .slot (.one .buckets (read "ix")) (read "slot") : Term locals .maybe)).eval
      (meaning lib) (env f q count i) = some (some id) := cell
  rw [body, Stmt.run, readSlot]
  rfl

theorem stop (lib : Library) (count fuel : Nat) (done : Inspected f q i (.stop a)) :
    body.run (runtime lib) fuel (env f q count i) = some (.yielded a, env f q count i) := by
  cases done with
  | empty vacant =>
    have readSlot : ((.two .slot (.one .buckets (read "ix")) (read "slot") : Term locals .maybe)).eval
        (meaning lib) (env f q count i) = some none := vacant
    rw [body, Stmt.run, readSlot]
    rfl
  | hit cell same =>
    rw [candidate lib q count fuel cell, collision, Stmt.run, Stmt.run, test_eq, same]
    rfl

theorem step (lib : Library) (count fuel : Nat) (cap : Capacity f.buckets.length)
    (move : Inspected f q i .next) :
    body.run (runtime lib) fuel (env f q count i) =
      some (.skip, env f q count (mask f.buckets.length (i+1))) := by
  cases move with
  | collision cell diff =>
    have inside := (List.getElem?_eq_some_iff.mp cell).choose
    have small : i + 1 < 2^64 := Nat.lt_of_le_of_lt inside cap.word
    have incr : word (i+1) = some (i+1) := ite_eq_left small
    rw [candidate lib q count fuel cell, collision, Stmt.run, Stmt.run, test_eq, diff]
    simp only [thenDo, Option.pure_def, Option.bind_eq_bind, Option.bind_some, runtime,
      meaning, id_eq, Bool.false_eq_true, ↓reduceIte, advance, Stmt.run]
    simp [Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Ref.get, Ref.set,
      env, incr, unbind, mask]

theorem walk (lib : Library) (count fuel : Nat) (cap : Capacity f.buckets.length)
    (ran : f.walk q n i = some a) :
    repeatValue (body.run (runtime lib) fuel) n (env f q count i) =
      some (.yielded a, env f q count a.slot) := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [repeatValue]
    rcases walk_cases ran with done | ⟨move, left⟩
    · rw [stop lib count fuel done]
      cases done <;> rfl
    · rw [step lib count fuel cap move]
      exact ih left

/-- The checked probe yields the exact answer including the bucket
where it stopped, using the physical vector length as its budget. -/
theorem run (lib : Library) (count : Nat) (cap : Capacity f.buckets.length)
    (ran : f.probe q = some a) :
    code.run (runtime lib) f.buckets.length
      (f.nodes, ⟨f.hashes, f.buckets, count⟩, q.node, q.hash, ()) = some a := by
  have sub : 1 ≤ f.buckets.length := cap.pos
  have done := walk lib count f.buckets.length cap ran
  simp [code, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning,
    read, ref, Prove.Source.resolve, Ref.get, args, sub]
  erw [done]
  rfl

end Blood.Compiler.Infer.Intern.Source.Probe
