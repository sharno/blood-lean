/-! A forward dataflow certificate states a local obligation per control edge.
A finite path may revisit a block arbitrarily often. An absent abstract state
is distinct from a reached state with no facts. -/

namespace Blood.Compiler.Dataflow

/-- Instructions are in execution order. -/
structure Block (α : Type) where
  /-- Instructions belonging to this block. -/
  code : List α
  /-- All possible outgoing block labels. -/
  next : List Nat
deriving DecidableEq

/-- Labels are indices in the block vector. -/
structure Graph (α : Type) where
  /-- Initial block label. -/
  entry : Nat
  /-- Includes dead blocks. -/
  blocks : List (Block α)
deriving DecidableEq

variable {α σ : Type}

/-- A concrete path to a block boundary, recording instructions already run. -/
inductive Arrives (g : Graph α) : Nat → List α → Prop where
  /-- Execution begins with no prior instructions. -/
  | start : Arrives g g.entry []
  /-- Follow an edge after executing the whole block. -/
  | edge {i j b trace} (before : Arrives g i trace)
      (read : g.blocks[i]? = some b) (link : j ∈ b.next) :
      Arrives g j (trace ++ b.code)

/-- A reachable instruction, together with its entire dynamic prefix. -/
structure Before (g : Graph α) (trace : List α) (op : α) : Prop where
  /-- One visit and a split at the instruction in its block. -/
  visit : ∃ i b prior pre post, Arrives g i prior ∧ g.blocks[i]? = some b ∧
    b.code = pre ++ op :: post ∧ trace = prior ++ pre

/-- An abstract transfer monotone in the covering relation. -/
structure Analysis (α σ : Type) where
  /-- Abstract state on entry from outside the graph. -/
  seed : σ
  /-- Interpret one instruction. -/
  step : σ → α → σ
  /-- The left argument accounts for all behaviors of the right. -/
  covers : σ → σ → Prop
  /-- A state always covers itself. -/
  refl : ∀ x, covers x x
  /-- Coverage composes. -/
  trans : ∀ {x y z}, covers x y → covers y z → covers x z
  /-- An abstract step can simulate a more precise one. -/
  mono : ∀ {x y}, covers x y → ∀ a, covers (step x a) (step y a)

namespace Analysis

variable {D : Analysis α σ} {g : Graph α} {state : Nat → Option σ}

/-- One local obligation. A branch to an unmarked label fails. -/
def Includes (D : Analysis α σ) (state : Nat → Option σ) (i : Nat) (y : σ) : Prop :=
  ∃ x, state i = some x ∧ D.covers x y

/-- All obligations to replay every reachable instruction and edge. -/
structure Solution (D : Analysis α σ) (g : Graph α) (state : Nat → Option σ) : Prop where
  /-- Includes the external entry, even when there are back-edges to it. -/
  start : D.Includes state g.entry D.seed
  /-- No reached label lies outside the table. -/
  valid : ∀ {i x}, state i = some x → ∃ b, g.blocks[i]? = some b
  /-- Transfer the whole block before checking each successor. -/
  edge : ∀ {i b x}, g.blocks[i]? = some b → state i = some x →
    ∀ j ∈ b.next, D.Includes state j (b.code.foldl D.step x)

/-- A checked invariant at each program point within a reached block. -/
def Local (D : Analysis α σ) (g : Graph α) (state : Nat → Option σ)
    (P : σ → α → Prop) : Prop :=
  ∀ {i b x}, g.blocks[i]? = some b → state i = some x →
    ∀ pre op post, b.code = pre ++ op :: post → P (pre.foldl D.step x) op

theorem mono_list {x y : σ} (cov : D.covers x y) (ops : List α) :
    D.covers (ops.foldl D.step x) (ops.foldl D.step y) := by
  induction ops generalizing x y with
  | nil => exact cov
  | cons a rest ih => exact ih (D.mono cov a)

theorem Solution.arrives (ok : D.Solution g state) {i : Nat} {trace : List α}
    (path : Arrives g i trace) : D.Includes state i (trace.foldl D.step D.seed) := by
  induction path with
  | start => exact ok.start
  | edge prev read link ih =>
    obtain ⟨x, hx, cov⟩ := ih
    obtain ⟨y, hy, h⟩ := ok.edge read hx _ link
    rw [List.foldl_append]
    exact ⟨y, hy, D.trans h (mono_list cov _)⟩

/-- Use a local invariant on all finite paths, with no bound on loop visits. -/
theorem Solution.before (ok : D.Solution g state) {P : σ → α → Prop}
    (loc : D.Local g state P) {trace : List α} {op : α} (atOp : Before g trace op) :
    ∃ x, D.covers x (trace.foldl D.step D.seed) ∧ P x op := by
  obtain ⟨i, b, prior, pre, post, path, read, split, rfl⟩ := atOp.visit
  obtain ⟨x, hx, cov⟩ := ok.arrives path
  rw [List.foldl_append]
  exact ⟨_, mono_list cov pre, loc read hx pre op post split⟩

end Analysis
end Blood.Compiler.Dataflow
