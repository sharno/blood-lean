import Blood.Prove.Source.Program
import Blood.Prove.Witness.Sound

namespace Blood.Prove.Source
open Witness

/-- The helper always returns, even when its result is an absent sum. -/
theorem add_eval (a b : Int64) : arithmetic.add a b = some (checkedAdd a b) := by
  dsimp [arithmetic, addBody, Block.eval, Block.run, Expr.eval, Test.eval, var, resolve,
    Ref.get, Option.get, Option.bind, Option.map, Bind.bind, Pure.pure]
  dsimp only [checkedAdd]
  cases decide (a ≥ 0) == decide (b ≥ 0) <;>
    cases decide (a + b ≥ 0) != decide (a ≥ 0) <;> rfl

/-- Mutable locals together with the fixed arguments. -/
def frame (g : Graph) (q : Query) (ids : List UInt32) (s : Cursor) : Env locals :=
  (s.sum, s.current, ids.length, g.edges, g.active, g.limit, q.src, q.dst, q.bound, ids, ())

/-- Evaluate one iteration and pop the index variable. -/
def step (i : Nat) (env : Env locals) : Option (Control .verdict locals) :=
  (iteration.run arithmetic (i, env)).map dropLocal

variable {g : Graph} {q : Query} {ids : List UInt32} {s : Cursor} {i : Nat} {j : UInt32}

/-- Every scheduled lookup is defined, even if the witness is going
to be rejected in this iteration. -/
theorem step_eval (bounded : g.active ≤ g.edges.length) (read : ids[i]? = some j) :
    step i (frame g q ids s) = some (match advance g s j with
      | .ok next => Control.more (frame g q ids next)
      | .error err => Control.answer (.reject err i)) := by
  dsimp [step, iteration, Block.run, Expr.eval, Test.eval, var, put, resolve, frame,
    Ref.get, Ref.set, Option.get, Option.bind, Option.map, Bind.bind, Pure.pure]
  simp only [read, resume, dropLocal, advance, decide_eq_true_eq]
  by_cases out : j.toNat ≥ g.active
  · simp [out]
  have inside := Nat.lt_of_not_ge out
  have present := Nat.lt_of_lt_of_le inside bounded
  rw [ite_eq_right out, ite_eq_right out, List.getElem?_eq_getElem present]
  dsimp [dropLocal, resume]
  rw [add_eval]
  generalize g.edges[j.toNat] = e
  by_cases left : e.a.toNat ≥ g.limit
  · simp [left]
  by_cases right : e.b.toNat ≥ g.limit
  · simp [left, right]
  simp [left, right]
  by_cases ok : e.a = s.current
  · simp only [ok, ↓reduceIte]
    cases checkedAdd s.sum e.c <;> rfl
  · simp [ok]

/-- After normal completion, the source's two guards and final record
construction agree with the empty-suffix case of replay. -/
theorem finish_eval :
    finished.run arithmetic (frame g q ids s) =
      some (.answer (walk g q ids.length s [])) := by
  dsimp [finished, Block.run, Expr.eval, Test.eval, var, resolve, frame, resume,
    Ref.get, Option.get, Option.bind, Option.map, Bind.bind, Pure.pure, walk]
  by_cases equal : s.current = q.dst <;> by_cases large : s.sum > q.bound <;> simp [equal, large]

/-- At an arbitrary iteration, the original vector suffix agrees with the
remaining path. The result includes the absolute diagnostic offset. -/
theorem loop_eval {todo : List UInt32}
    (bounded : g.active ≤ g.edges.length) (suffix : ids.drop i = todo)
    (count : i + todo.length = ids.length) :
    (iterate step i (frame g q ids s) todo.length).bind
      (resume (fun env => finished.run arithmetic env)) =
      some (.answer (walk g q i s todo)) := by
  induction todo generalizing s i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at count
    subst i
    exact finish_eval
  | cons j todo ih =>
    have lookup : ids[i]? = some j := by
      have first := congrArg (fun xs => xs[0]?) suffix
      simpa using first
    have next : ids.drop (i + 1) = todo := by
      rw [← List.drop_drop, suffix]
      rfl
    rw [List.length_cons, iterate, step_eval bounded lookup, walk]
    cases advance g s j with
    | error => rfl
    | ok cursor =>
      simp only [List.length_cons] at count
      exact ih next (by omega)

/-- The loop starts at zero and evaluates its upper limit once. -/
theorem range_eval (bounded : g.active ≤ g.edges.length) :
    loop.run arithmetic (frame g q ids s) =
      some (.answer (walk g q 0 s ids)) :=
  loop_eval (q := q) (s := s) (i := 0) (ids := ids) bounded rfl (Nat.zero_add _)

/-- Executing the scoped source function always yields the model verdict
on arbitrary inputs, even if an argument check or a later step fails. -/
theorem path_eval (g : Graph) (q : Query) (ids : List UInt32) :
    linked.replayPath g.edges g.active g.limit q.src q.dst q.bound ids =
      some (replay g q ids) := by
  dsimp [linked, pathBody, Block.eval, Block.run, Expr.eval, Test.eval, var, resolve,
    Ref.get, Option.get, Option.bind, Option.map, Bind.bind, Pure.pure, resume, dropLocal]
  unfold replay
  by_cases bounded : g.active ≤ g.edges.length
  · have run := range_eval (ids := ids) (q := q) (s := ⟨q.src, 0⟩) bounded
    unfold frame at run
    rw [run]
    simp [Nat.not_lt.mpr bounded]
    by_cases emptyIds : ids = []
    · by_cases same : q.src = q.dst <;> by_cases neg : q.bound < 0 <;>
        simp [emptyIds, same, neg, resume]
    · by_cases left : g.limit ≤ q.src.toNat <;> by_cases right : g.limit ≤ q.dst.toNat <;>
        simp [emptyIds, left, right]
  · simp [Nat.lt_of_not_ge bounded]

/-- The Boolean wrapper invokes the scoped function with its widened
vertex limit, and inspects only the variant. -/
theorem check_eval (edges : List Edge) (active : Nat) (q : Query) (ids : List UInt32) :
    checkBody.eval linked (edges, active, q.src, q.dst, q.bound, ids, ()) =
      some (check edges active q ids) := by
  dsimp [checkBody, Block.eval, Block.run, Expr.eval, var, resolve, Ref.get, Option.get,
    Option.bind, Option.map, Bind.bind, Pure.pure]
  have ok := path_eval ⟨edges, active, 2^64-1⟩ q ids
  rw [ok, check]
  cases replay ⟨edges, active, 2^64-1⟩ q ids <;> rfl

/-- The cycle entry point reads the first edge only after both required
checks. It preserves all failure details except the two named remappings. -/
theorem cycle_eval (g : Graph) (ids : List UInt32) :
    cycleBody.eval linked (g.edges, g.active, g.limit, ids, ()) =
      some (cycle g ids) := by
  dsimp [cycleBody, Block.eval, Block.run, Expr.eval, Test.eval, var, resolve, Ref.get,
    Option.get, Option.bind, Option.map, Bind.bind, Pure.pure, resume, dropLocal]
  unfold cycle
  by_cases bounded : g.active ≤ g.edges.length
  · cases ids with
    | nil => simp [Nat.not_lt.mpr bounded]
    | cons i tail =>
      simp [Nat.not_lt.mpr bounded]
      by_cases inactive : g.active ≤ i.toNat
      · simp [inactive]
      have present := Nat.lt_of_lt_of_le (Nat.lt_of_not_ge inactive) bounded
      simp [inactive, List.getElem?_eq_getElem present]
      generalize g.edges[i.toNat] = e
      have ok := path_eval g ⟨e.a, e.a, -1⟩ (i :: tail)
      rw [ok]
      cases replay g ⟨e.a, e.a, -1⟩ (i :: tail) with
      | valid => rfl
      | reject err => cases err <;> rfl
  · simp [Nat.lt_of_not_ge bounded]

end Blood.Prove.Source
