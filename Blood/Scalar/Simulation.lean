import Blood.Scalar.Recover

/-! An invariant relating the symbolic contents of every defined temporary
to concrete execution. It also remembers all untouched inputs and lengths. -/
namespace Blood.Scalar.Recover
open Blood.Compiler

/-- One invocation. The arbitrary word outside the slice is unobservable. -/
structure Call (k : ABI) where
  /-- Function arithmetic mode. -/
  mode : Mode
  /-- Source-level arguments. -/
  args : Inputs k
  /-- Unspecified backing memory beyond the slice. -/
  outside : Nat

variable {k : ABI}

/-- Corresponding initial payloads. -/
def Call.initial (c : Call k) := memory k c.args c.outside

/-- A successful expression evaluation represents the raw register bits.
For comparisons we retain the two individual witnesses. -/
def Binding.Represents (c : Call k) (n : Nat) : Binding k → Prop
  | .word e => ∃ x, e.eval c.mode c.args = .ok x ∧ n = x.val
  | .greater l r => ∃ x y, l.eval c.mode c.args = .ok x ∧ r.eval c.mode c.args = .ok y ∧
      n = if decide (x.val > y.val) then 1 else 0

/-- The source parameters never change. A temporary may be rebound. -/
structure Holds (c : Call k) (ρ : Env k) (m : Memory) : Prop where
  /-- Sound symbolic bindings. -/
  regs : ∀ i b, ρ i = some b → b.Represents c (m.reg i)
  /-- Preservation of the contents of every local projection. -/
  locals : ∀ i path, m.value ⟨.local i, path⟩ = c.initial.value ⟨.local i, path⟩
  /-- No operation changes the lengths of the arguments. -/
  sizes : m.length = c.initial.length

variable {c : Call k} {ρ : Env k} {m : Memory} {i : Nat} {e : Expr k}

theorem initial_holds (c : Call k) : Holds c (fun _ => none) c.initial :=
  ⟨fun _ _ h => by contradiction, fun _ _ => rfl, rfl⟩

theorem Holds.put (ok : Holds c ρ m) (dst : Nat) (b : Binding k) (n : Nat)
    (rep : b.Represents c n) :
    Holds c (ρ.put dst b) (m.write (temp dst) n) := by
  constructor
  · intro j v lookup
    unfold Env.put at lookup
    split at lookup
    · rename_i eq
      subst j
      cases lookup
      rw [Memory.reg, show (m.write (temp dst) n).value ⟨.temp dst, []⟩ = n from
        m.write_here (temp dst) n]
      exact rep
    · rename_i ne
      rw [Memory.reg, Memory.write_elsewhere (by simp [temp, Place.address, ne])]
      exact ok.regs j v lookup
  · intro j path
    rw [Memory.write_elsewhere (by simp [temp, Place.address])]
    exact ok.locals j path
  · exact ok.sizes

theorem Holds.word (ok : Holds c ρ m) (got : ρ.word i = some e) :
    ∃ x, e.eval c.mode c.args = .ok x ∧ m.reg i = x.val := by
  cases h : ρ i with
  | none => simp [Env.word, h] at got
  | some b =>
    cases b with
    | greater => simp [Env.word, h] at got
    | word v =>
      simp [Env.word, h] at got
      subst v
      exact ok.regs i _ h

theorem Holds.param (ok : Holds c ρ m) (v : Var k) :
    m.value ⟨.local (position v), []⟩ = (v.get c.args).val := by
  rw [ok.locals]
  cases v <;> rfl

theorem Holds.subscript {a : Call .slice} {env : Env .slice} (ok : Holds a env m)
    {x : U64} (index : m.reg i = x.val) (dst : Nat) :
    Action.eval m (.copy (element i) (temp dst)) =
      match bits (element i) (a.args.1.get x) with
      | .ok n => .ok (m.write (temp dst) n)
      | .error t => .error t := by
  have size : m.length ⟨.local 0, []⟩ = a.args.1.size := by rw [ok.sizes]; rfl
  have valid : m.inBounds (element i) = decide (x.val < a.args.1.size) := by
    simp [Memory.inBounds, element, Place.address, Step.evaluate, Memory.check, size, index]
  have cell : (element i).address m.reg = ⟨.local 0, [.index ⟨x.val⟩]⟩ := by
    simp [element, Place.address, Step.evaluate, index]
  rw [Action.eval, valid, cell, ok.locals]
  have bound : m.inBounds (temp dst) = true := rfl
  rw [bound, ite_eq_left rfl]
  by_cases h : x.val < a.args.1.size
  · rw [ite_eq_left (decide_eq_true h), Slice.get, dite_eq_left h]
    change Except.ok (m.write (temp dst)
      (if p : x.val < a.args.1.size then (a.args.1.read ⟨x.val, p⟩).val else a.outside)) = _
    rw [dite_eq_left h]
    rfl
  · rw [ite_eq_right (by simp [h]), Slice.get, dite_eq_right h]
    rfl

end Blood.Scalar.Recover
