import Blood.Compiler.Dataflow.Forward

namespace Blood.Compiler.Dataflow

/-- A proposed abstract value at the entry of a block. -/
structure Marked (α σ : Type) where
  /-- Unseen blocks have no incoming state. -/
  input : Option σ
  /-- Code and outgoing labels. -/
  block : Block α
deriving DecidableEq

/-- Block tables and their proposed entry states have the same length by construction. -/
structure Certificate (α σ : Type) where
  /-- Starting label. -/
  entry : Nat
  /-- Proposed facts and graph. -/
  rows : List (Marked α σ)
deriving DecidableEq

namespace Certificate

variable {α σ : Type} (t : Certificate α σ)

/-- Forget every supplied invariant. -/
def graph : Graph α := ⟨t.entry, t.rows.map Marked.block⟩

/-- Absent blocks never claim reachability. -/
def state (i : Nat) : Option σ := t.rows[i]?.bind Marked.input

/-- The executable part of a check needs just the step and initial value,
a sound comparison and an instruction predicate. -/
structure Checker (α σ : Type) where
  /-- External entry state. -/
  seed : σ
  /-- Abstract transfer. -/
  step : σ → α → σ
  /-- Check that the proposed entry accounts for a new contribution. -/
  covers : σ → σ → Bool
  /-- Check each instruction, before transferring its effect. -/
  accepts : σ → α → Bool

variable (c : Checker α σ)

/-- Check a block sequentially. Ignoring a failed obligation would permit
wrong answers even in a terminal block with no outgoing edges. -/
def scan (x : σ) : List α → Option σ
  | [] => some x
  | op :: ops => if c.accepts x op then scan (c.step x op) ops else none

/-- No contribution can flow to a missing or unseen successor. -/
def includes (i : Nat) (x : σ) : Bool := (t.state i).any (c.covers · x)

/-- Only reached blocks contribute edges. -/
def checkRow (r : Marked α σ) : Bool :=
  match r.input with
  | none => true
  | some x => (scan c x r.block.code).any fun out =>
      r.block.next.all fun j => t.includes c j out

/-- One pass through the table, independent of loop depth. -/
def check : Bool := t.includes c t.entry c.seed && t.rows.all (t.checkRow c)

variable {t c} {D : Analysis α σ} {i : Nat} {b : Block α} {x out : σ} {ops : List α}

theorem scan_sound (ok : scan c x ops = some out) :
    out = ops.foldl c.step x ∧
      ∀ pre op post, ops = pre ++ op :: post → c.accepts (pre.foldl c.step x) op = true := by
  induction ops generalizing x with
  | nil =>
    simp only [scan, Option.some.injEq] at ok
    exact ⟨ok.symm, by simp⟩
  | cons a rest ih =>
    rw [scan] at ok
    split at ok
    · rename_i yes
      obtain ⟨eq, good⟩ := ih ok
      refine ⟨eq, ?_⟩
      intro pre op post h
      cases pre with
      | nil => cases h; exact yes
      | cons first tail => cases h; exact good tail op post rfl
    · contradiction

theorem row_of_read (read : t.graph.blocks[i]? = some b) (hit : t.state i = some x) :
    (⟨some x, b⟩ : Marked α σ) ∈ t.rows := by
  simp only [graph, List.getElem?_map, Option.map_eq_some_iff] at read
  obtain ⟨⟨v, b⟩, get, rfl⟩ := read
  simp [state, get] at hit
  subst v
  exact List.mem_of_getElem? get

theorem row_checked (ok : t.check c = true) (read : t.graph.blocks[i]? = some b)
    (hit : t.state i = some x) :
    scan c x b.code = some (b.code.foldl c.step x) ∧
    ∀ j ∈ b.next, t.includes c j (b.code.foldl c.step x) = true := by
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (row_of_read read hit)
  simp only [checkRow, Option.any_eq_true, List.all_eq_true] at test
  obtain ⟨out, success, edges⟩ := test
  have done := (scan_sound success).1
  subst out
  exact ⟨success, edges⟩

theorem sound (ok : t.check c = true) (seed : c.seed = D.seed) (transfer : c.step = D.step)
    (valid : ∀ a b, c.covers a b = true → D.covers a b) :
    D.Solution t.graph t.state ∧ D.Local t.graph t.state (fun a op => c.accepts a op = true) := by
  have inc {j y} (h : t.includes c j y = true) : D.Includes t.state j y := by
    simp only [includes, Option.any_eq_true] at h
    obtain ⟨z, hz, rel⟩ := h
    exact ⟨z, hz, valid _ _ rel⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← seed]; exact inc (Bool.and_eq_true_iff.mp ok).1
  · intro j a hit
    obtain ⟨row, get, _⟩ := Option.bind_eq_some_iff.mp hit
    exact ⟨row.block, by simp [graph, get]⟩
  · intro j block a read hit k hk
    rw [← transfer]
    exact inc ((row_checked ok read hit).2 k hk)
  · intro j block a read hit pre op post split
    rw [← transfer]
    exact (scan_sound (row_checked ok read hit).1).2 pre op post split

end Certificate
end Blood.Compiler.Dataflow
