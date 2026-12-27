import Blood.Compiler.Infer.Intern.Source.Inspect

namespace Blood.Compiler.Infer.Intern.Source.Place
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Alternatives Exit Outcome unbind repeatValue
  repeatWhile resume thenDo dropBindings inject)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n : Nat} {q : Key} {a : Answer} {id : TypeId} {f : Frame}
variable {idx fuel : Nat} {bs : Buckets}

/-- Keep the original mask and search key across collisions. -/
def env (f : Frame) (q : Key) (idx i : Nat) (bs : Buckets) : Environment Value locals :=
  (i, q.node, q.hash, f.buckets.length - 1, f.nodes, f.hashes, bs, idx, ())

theorem test_eq (lib : Library) (f : Frame) (q : Key) (idx i : Nat) (id : TypeId) :
    test.eval (meaning lib) (id.index, id, env f q idx i f.buckets) = check f q id := by
  simp [test, matchesKey, env, Prove.Source.Typed.Term.eval, meaning, read, ref,
    Prove.Source.resolve, Ref.get, check, Option.bind_assoc]
  congr 1
  funext x
  by_cases eq : x = q.hash <;> simp [eq]

/-- With an occupied bucket the matched candidate and widened ID
disappear when the arm exits, preserving any update of slot. -/
theorem candidate (lib : Library) (q : Key) (idx fuel : Nat)
    (cell : f.buckets[i]? = some (some id)) :
    body.run (runtime lib) fuel (env f q idx i f.buckets) =
      unbind (unbind (collision.run (runtime lib) fuel (id.index, id, env f q idx i f.buckets))) := by
  have readSlot : ((.two .slot (read "buckets") (read "slot") : Term locals .maybe)).eval
      (meaning lib) (env f q idx i f.buckets) = some (some id) := cell
  rw [body, Stmt.run, readSlot]
  rfl

theorem insert (lib : Library) (q : Key) (fuel : Nat) (fits : idx < 2^32)
    (cell : f.buckets[i]? = some none) :
    write.run (runtime lib) fuel (env f q idx i f.buckets) =
      some (.normal, env f q idx i (f.buckets.set i (some ⟨idx⟩))) := by
  have inside := (List.getElem?_eq_some_iff.mp cell).choose
  have nar : narrow idx = some ⟨idx⟩ := ite_eq_left fits
  simp [write, Stmt.run, runtime, act, Prove.Source.Typed.Term.eval, meaning, env,
    read, ref, Prove.Source.resolve, Ref.get, Ref.set, Target.get, Target.set, put, inside, nar]

theorem stop (lib : Library) (fuel : Nat) (fits : idx < 2^32) (done : Inspected f q i (.stop a)) :
    body.run (runtime lib) fuel (env f q idx i f.buckets) =
      some (.stop, env f q idx i (place f.buckets ⟨idx⟩ a)) := by
  cases done with
  | empty vacant =>
    have readSlot : ((.two .slot (read "buckets") (read "slot") : Term locals .maybe)).eval
        (meaning lib) (env f q idx i f.buckets) = some none := vacant
    rw [body, Stmt.run, readSlot]
    change (thenDo (write.run (runtime lib) fuel (env f q idx i f.buckets))
      ((.stop : Code none locals).run (runtime lib) fuel)).map _ = _
    rw [insert lib q fuel fits vacant]
    rfl
  | hit cell same =>
    rw [candidate lib q idx fuel cell, collision, Stmt.run, Stmt.run, test_eq, same]
    rfl

theorem step (lib : Library) (idx fuel : Nat) (cap : Capacity f.buckets.length)
    (move : Inspected f q i .next) :
    body.run (runtime lib) fuel (env f q idx i f.buckets) =
      some (.skip, env f q idx (mask f.buckets.length (i+1)) f.buckets) := by
  cases move with
  | collision cell diff =>
    have inside := (List.getElem?_eq_some_iff.mp cell).choose
    have small : i + 1 < 2^64 := Nat.lt_of_le_of_lt inside cap.word
    have incr : word (i+1) = some (i+1) := ite_eq_left small
    rw [candidate lib q idx fuel cell, collision, Stmt.run, Stmt.run, test_eq, diff]
    simp only [thenDo, Option.pure_def, Option.bind_eq_bind, Option.bind_some, runtime,
      meaning, id_eq, Bool.false_eq_true, ↓reduceIte, advance, Stmt.run]
    simp [Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Ref.get, Ref.set,
      env, incr, unbind, mask]

theorem walk (lib : Library) (fuel : Nat) (fits : idx < 2^32) (cap : Capacity f.buckets.length)
    (ran : f.walk q n i = some a) :
    repeatWhile (fun _ => some true) (body.run (runtime lib) fuel) n (env f q idx i f.buckets) =
      some (.normal, env f q idx a.slot (place f.buckets ⟨idx⟩ a)) := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [repeatWhile]
    rcases walk_cases ran with done | ⟨move, left⟩
    · simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, stop lib fuel fits done]
      cases done <;> rfl
    · simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, step lib idx fuel cap move]
      exact ih left

/-- The checked procedure returns all four arguments. Only the
mutable bucket vector changes, exactly as in the model. -/
theorem exec (lib : Library) (fits : id.index < 2^32) (cap : Capacity f.buckets.length)
    (ran : f.placeAt id = some bs) :
    code.exec (runtime lib) f.buckets.length (f.nodes, f.hashes, f.buckets, id.index, ()) =
      some (f.nodes, f.hashes, bs, id.index, ()) := by
  have sub : 1 ≤ f.buckets.length := cap.pos
  simp only [Frame.placeAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ran
  obtain ⟨h, cached, row, node, a, searched, rfl⟩ := ran
  have done := walk lib f.buckets.length fits cap searched
  simp [code, Routine.exec, Stmt.run, Prove.Source.Typed.Term.eval, runtime, meaning,
    read, ref, Prove.Source.resolve, Ref.get, args, sub, cached, node]
  erw [done]
  rfl

end Blood.Compiler.Infer.Intern.Source.Place
