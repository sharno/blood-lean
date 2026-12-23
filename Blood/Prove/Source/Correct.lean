import Blood.Prove.Source.Simulation
import Blood.Prove.Witness.Positions

namespace Blood.Prove.Source
open Witness

variable {r : Ty} {Γ : Context}

/-- The corresponding loop using an actual u64 induction variable.
The remaining iteration count is the mathematical size of the range. -/
def iterateWord (body : Nat → Env Γ → Option (Control r Γ)) (start : UInt64) (env : Env Γ) :
    Nat → Option (Control r Γ)
  | 0 => some (.more env)
  | fuel + 1 => (body start.toNat env).bind
      (resume (fun state => iterateWord body (start+1) state fuel))

/-- The source interpreter's natural counters give the same execution
as word counters up to any representable exclusive endpoint. -/
theorem iterateWord_eq (body : Nat → Env Γ → Option (Control r Γ)) (start : UInt64)
    (env : Env Γ) (count : Nat) (endFits : start.toNat + count < 2^64) :
    iterateWord body start env count = iterate body start.toNat env count := by
  induction count generalizing start env with
  | zero => rfl
  | succ count ih =>
    have next : (start + 1).toNat = start.toNat + 1 := by
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
    rw [iterateWord, iterate]
    cases body start.toNat env with
    | none => rfl
    | some control =>
      cases control with
      | answer => rfl
      | more state =>
        have recur := ih (start+1) state (by rw [next]; omega)
        rw [next] at recur
        exact recur

/-- Exact result of the signed helper, including legitimate overflows.
The outer option is present even when the inner option is empty. -/
theorem signed (a b : Int64) :
    ∃ out, arithmetic.add a b = some out ∧
      ∀ s : Int64, out = some s ↔ s.toInt = a.toInt + b.toInt :=
  ⟨checkedAdd a b, add_eval a b, checkedAdd_eq a b⟩

/-- All results carry positions representable by the source ABI. -/
def InBounds (indices : List UInt32) (out : Verdict) : Prop :=
  out.position ≤ indices.length ∧ ∃ n : UInt64, n.toNat = out.position

private theorem inBounds {ids : List UInt32} {v : Verdict} (fits : ids.length < 2^64)
    (within : v.position ≤ ids.length) : InBounds ids v :=
  ⟨within, UInt64.ofNatLT v.position (Nat.lt_of_le_of_lt within fits), rfl⟩

/-- There is always an answer from the scoped source. On success it
certifies both the exact path and the inequality in all satisfying models. -/
theorem path (g : Graph) (q : Query) (ids : List UInt32) (fits : ids.length < 2^64) :
    ∃ out, linked.replayPath g.edges g.active g.limit q.src q.dst q.bound ids = some out ∧
      InBounds ids out ∧
      (∀ sum k, out = .valid sum k ↔ k = ids.length ∧ Certificate g q ids sum.toInt) ∧
      ∀ sum k, out = .valid sum k → ∀ ρ, Satisfies g.edges g.active ρ →
        ρ q.src - ρ q.dst ≤ sum.toInt ∧ sum.toInt ≤ q.bound.toInt :=
  ⟨replay g q ids, path_eval g q ids, inBounds fits replay_position, fun _ _ => replay_valid,
    fun _ _ yes _ model => ⟨(replay_sound yes model).1, (replay_sound yes model).2.1⟩⟩

/-- Every true result of the Boolean wrapper justifies the requested
inequality on the original active prefix. -/
theorem boolean (edges : List Edge) (active : Nat) (q : Query) (ids : List UInt32) :
    ∃ yes, checkBody.eval linked (edges, active, q.src, q.dst, q.bound, ids, ()) = some yes ∧
      (yes = true → ∀ ρ, Satisfies edges active ρ → ρ q.src - ρ q.dst ≤ q.bound.toInt) :=
  ⟨_, check_eval edges active q ids, fun accepted _ model => check_sound accepted model⟩

/-- No valuation of the vertices can satisfy the active inequalities
after a successful source-level cycle check. -/
theorem contradiction (g : Graph) (ids : List UInt32) (fits : ids.length < 2^64) :
    ∃ out, cycleBody.eval linked (g.edges, g.active, g.limit, ids, ()) = some out ∧
      InBounds ids out ∧
      ∀ sum k, out = .valid sum k → ¬ ∃ ρ, Satisfies g.edges g.active ρ :=
  ⟨_, cycle_eval g ids, inBounds fits cycle_position, fun _ _ yes => cycle_unsatisfiable yes⟩

end Blood.Prove.Source
