import Blood.Scalar.BIR.Guard
import Blood.Scalar.BIR.Machine

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

open Compiler.Machine

variable {k : ABI}

/-- State of a single symbolic path, including the ownership tags used
for the next instruction. Registers may be overwritten. Facts concern
immutable expressions over the arguments. -/
structure Cursor (k : ABI) where
  /-- Occupancy and loans. -/
  tags : Store Compiler.Place
  /-- Meaning of each currently bound temporary. -/
  env : Recover.Env k
  /-- True branch conditions and completed evaluations. -/
  path : History k

/-- The symbolic state corresponds to the concrete frame. -/
structure Represents (c : Recover.Call k) (q : Cursor k) (f : Frame) : Prop where
  /-- The same tags guard each operation. -/
  tags : f.store = q.tags
  /-- Actual inputs, words and comparisons. -/
  values : Recover.Holds c q.env f.memory
  /-- Each path fact is true of these arguments. -/
  known : Known c q.path

/-- Only an operation whose check has been removed needs a proof. -/
def justify (path : History k) (policy : Guard) (u : Recover.Update k) : Bool :=
  match policy, u with
  | .runtime, _ => true
  | .required, .visit _ e => proves path e
  | .required, .bind .. | .required, .skip => false

/-- Only normal successors may use the value of this computation. -/
def record (path : History k) : Recover.Update k → History k
  | .visit _ e => .done e :: path
  | .skip | .bind .. => path

/-- Simulate the original instruction before extending the symbolic path. -/
def scan (mode : Mode) (q : Cursor k) (i : Inst) : Option (Cursor k) := do
  let tags ← Compiler.execute i.op q.tags
  let a ← i.op.action
  let inst ← Recover.recover k mode a
  let u ← inst.val.replay q.env
  if justify q.path i.guard u then return ⟨tags, u.after q.env, record q.path u⟩ else none

variable {c : Recover.Call k} {q out : Cursor k} {f : Frame} {path : History k}
  {u : Recover.Update k} {policy : Guard} {ρ : Recover.Env k} {m : Memory}

/-- An actual failure cannot happen in a proved step. Evaluate the
simulation at a total continuation to distinguish all faults from
any successful expression. -/
theorem actual_failure {t : Trap} (known : Known c path)
    (checked : justify path policy u = true) (failed : Recover.Advances c ρ u (.error t)) :
    policy = .runtime := by
  cases policy with
  | runtime => rfl
  | required =>
    cases u with
    | skip | bind => contradiction
    | visit i e =>
      obtain ⟨x, got⟩ := known.defined checked
      have impossible := failed (.ret (.lit 0))
      simp only [Recover.Update.before, Trace.eval, got, ok_bind, Expr.eval] at impossible
      cases t <;> simp [project, answer] at impossible

/-- A successful update justifies remembering its value even if its
destination register will be reused. -/
theorem normal_path (known : Known c path) (held : Recover.Holds c (u.after ρ) m) :
    Known c (record path u) := by
  cases u with
  | skip | bind => exact known
  | visit i e =>
    have found : (Recover.Update.visit i e).after ρ i = some (.word e) := by
      simp [Recover.Update.after, Recover.Env.put]
    obtain ⟨x, val, _⟩ := held.regs i _ found
    exact known.add (f := .done e) ⟨x, val⟩

/-- A concrete trap ends the block. A normal answer must realize the
computed symbolic state. -/
def Post (c : Recover.Call k) (q : Cursor k) : Except Trap Frame → Prop
  | .error _ => True
  | .ok f => Represents c q f

/-- Every admitted block is defined, with the same exact outcome as
restoring the runtime guards. -/
theorem scan_correct {code : List Inst} (ok : Represents c q f)
    (seen : code.foldlM (scan c.mode) q = some out) :
    ∃ result, executeBlock code f = some result ∧
      instructions (code.map Inst.op) f = some result ∧ Post c out result := by
  induction code generalizing q f with
  | nil =>
    cases seen
    exact ⟨.ok f, rfl, rfl, ok⟩
  | cons i code ih =>
    rw [List.foldlM_cons] at seen
    obtain ⟨next, stepped, rest⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨tags, ran, stepped⟩ := Option.bind_eq_some_iff.mp stepped
    obtain ⟨a, action, stepped⟩ := Option.bind_eq_some_iff.mp stepped
    obtain ⟨⟨inst, rfl⟩, _, stepped⟩ := Option.bind_eq_some_iff.mp stepped
    obtain ⟨u, replay, stepped⟩ := Option.bind_eq_some_iff.mp stepped
    split at stepped <;> try contradiction
    rename_i passed
    cases stepped
    have simulation := Recover.replay_correct ok.values replay
    simp only [executeBlock, List.map_cons, instructions, ok.tags, ran, action,
      Option.bind_eq_bind, Option.bind_some]
    cases answer : (inst.action c.mode).eval f.memory with
    | error t =>
      rw [answer] at simulation
      rw [actual_failure ok.known passed simulation]
      exact ⟨.error t, rfl, rfl, trivial⟩
    | ok m =>
      rw [answer] at simulation
      exact ih (f := ⟨tags, m⟩)
        ⟨rfl, simulation.1, normal_path ok.known simulation.1⟩ rest

end Blood.Scalar.BIR
