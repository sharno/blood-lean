import Blood.Scalar.Simulation

/-! Correctness of the inverse for one instruction. An operation can
either establish the next invariant or terminate all continuations with
exactly the indicated fault. -/
namespace Blood.Scalar.Recover
open Blood.Compiler

variable {k : ABI}

/-- The two possibilities for one recovered action. -/
def Advances (c : Call k) (ρ : Env k) (u : Update k) : Except Trap Memory → Prop
  | .error t => ∀ tail, project (.trapped t) =
      some (answer ((u.before tail).eval c.mode c.args))
  | .ok m => Holds c (u.after ρ) m ∧ ∀ tail,
      (u.before tail).eval c.mode c.args = tail.eval c.mode c.args

variable {c : Call k} {ρ : Env k} {m : Memory} {dst : Nat}

private def store (m : Memory) (dst : Nat) : Except Trap Nat → Except Trap Memory
  | .ok n => .ok (m.write (temp dst) n)
  | .error t => .error t

private theorem event (ok : Holds c ρ m) (p : Compiler.Place) (e : Expr k) :
    Advances c ρ (.visit dst e) (store m dst (bits p (e.eval c.mode c.args))) := by
  cases h : e.eval c.mode c.args with
  | error fault =>
    intro tail
    simp only [Update.before, Trace.eval, h]
    cases fault <;> rfl
  | ok x =>
    refine ⟨ok.put dst (.word e) x.val ⟨x, h, rfl⟩, fun tail => ?_⟩
    simp only [Update.before, Trace.eval, h, ok_bind]

theorem replay_correct {inst : Instruction k} {u : Update k} (ok : Holds c ρ m)
    (got : inst.replay ρ = some u) :
    Advances c ρ u ((inst.action c.mode).eval m) := by
  cases inst with
  | endScope =>
    cases got
    exact ⟨ok, fun _ => rfl⟩
  | literal dst n =>
    cases got
    exact ⟨ok.put dst (.word (.lit n)) n.val ⟨n, rfl, rfl⟩, fun _ => rfl⟩
  | param dst v =>
    cases got
    exact ⟨ok.put dst (.word (.var v)) _ ⟨v.get c.args, rfl, ok.param v⟩, fun _ => rfl⟩
  | copy dst src =>
    obtain ⟨e, lookup, eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    exact ⟨ok.put dst (.word e) (m.reg src) (ok.word lookup), fun _ => rfl⟩
  | greater dst x y =>
    obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨r, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨a, ha, xa⟩ := ok.word left
    obtain ⟨b, hb, yb⟩ := ok.word right
    refine ⟨ok.put dst (.greater l r) (if decide (m.reg x > m.reg y) then 1 else 0)
      ⟨a, b, ha, hb, ?_⟩, fun _ => rfl⟩
    rw [xa, yb]
  | binary dst op x y =>
    obtain ⟨l, left, rest⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨r, right, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    obtain ⟨a, ha, xa⟩ := ok.word left
    obtain ⟨b, hb, yb⟩ := ok.word right
    have step := event (dst := dst) ok (temp dst) (.binary op l r)
    simp only [Expr.eval, ha, hb, ok_bind] at step
    rw [Instruction.action, Action.eval, xa, yb, operator_correct _ _ _ (temp dst) (decoded op),
      policy_correct]
    exact step
  | index dst i =>
    obtain ⟨e, lookup, eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    obtain ⟨x, hx, ix⟩ := ok.word lookup
    have step := event (dst := dst) ok (element i) (.read e)
    simp only [Expr.eval, hx, ok_bind] at step
    rw [Instruction.action, ok.subscript ix dst]
    exact step

end Blood.Scalar.Recover
