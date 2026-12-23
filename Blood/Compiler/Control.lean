import Blood.Compiler.Schema
import Blood.Cycles

/-! A basic block is one checked action followed by a control transfer.
The original execution relation uses raw block numbers and no certificate.
The graph used for checking has two labels per block. -/
namespace Blood.Compiler

/-- The nondeterministic control choices of a single terminator. -/
inductive Next : Term → Nat → Prop where
  /-- An unconditional jump. -/
  | jump (i : Nat) : Next (.jump i) i
  /-- Take the true arm. -/
  | yes {cond a b} : Next (.branch cond a b) a
  /-- Take the false arm. -/
  | no {cond a b} : Next (.branch cond a b) b

/-- The block action evaluates the instructions and the operand of the
terminator. Choosing a successor is a separate control-flow step. -/
inductive Arrives {σ : Type} (b : Body) (exec : Graph.Execute Block σ) (initial : σ) :
    Nat → σ → Prop where
  /-- Enter at the raw entry ordinal. -/
  | entry : Arrives b exec initial b.entry initial
  /-- Follow a real block in the exported table. -/
  | follow {i st block out j} :
      Arrives b exec initial i st → b.blocks[i]? = some block →
      exec block st = some out → Next block.term j → Arrives b exec initial j out

/-- A checked raw control transfer. Unreachable terminators require a separate
proof of unreachability and are rejected in this fragment. -/
def Term.routed (n : Nat) : Term → Bool
  | .jump i => decide (i < n)
  | .branch _ a b => decide (a < n ∧ b < n)
  | .ret _ | .raise .. | .trap => true
  | .unreachable => false

/-- Static well-formedness of the graph, including the entry ordinal. -/
def Body.routed (b : Body) : Bool :=
  decide (b.entry < b.blocks.length) && b.blocks.all (·.term.routed b.blocks.length)

/-- A body with bounded entry and successors. -/
abbrev Routed := { b : Body // b.routed = true }

namespace Routed

/-- Number of raw blocks. -/
abbrev size (p : Routed) : Nat := p.val.blocks.length

/-- Label of the instruction phase of a block. -/
def first (p : Routed) (i : Fin p.size) : Fin (p.size + p.size) := Fin.castAdd p.size i

/-- Label of the transfer phase of a block. -/
def last (p : Routed) (i : Fin p.size) : Fin (p.size + p.size) := Fin.natAdd p.size i

/-- Destination of an initial call. -/
def entry (p : Routed) : Fin p.size :=
  ⟨p.val.entry, of_decide_eq_true (Bool.and_eq_true_iff.mp p.property).1⟩

private theorem bounded (p : Routed) (i : Fin p.size) :
    (p.val.blocks.get i).term.routed p.size = true := by
  have ok := p.property
  simp only [Body.routed, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.2 _ (List.get_mem ..)

/-- Both edges of an unconditional jump go to the same successor. The two
labels prevent a returning block from skipping its instructions. -/
def dispatch (p : Routed) (term : Term) (ok : term.routed p.size = true) :
    Graph.Block Block (p.size + p.size) :=
  match term with
  | .jump i =>
    let target := p.first ⟨i, of_decide_eq_true ok⟩
    .branch target target
  | .branch _ a b =>
    have bound : a < p.size ∧ b < p.size := of_decide_eq_true ok
    .branch (p.first ⟨a, bound.1⟩) (p.first ⟨b, bound.2⟩)
  | .ret _ => .exit .success
  | .raise .. => .exit .failure
  | .trap => .trap
  | .unreachable => nomatch ok

/-- The finite graph that the certificate checks. -/
def code (p : Routed) : Graph.Code Block (p.size + p.size) :=
  Fin.addCases (motive := fun _ => Graph.Block Block (p.size + p.size))
    (fun i => .act (p.val.blocks.get i) (p.last i))
    (fun i => p.dispatch (p.val.blocks.get i).term (p.bounded i))

@[simp] theorem code_first (p : Routed) (i : Fin p.size) :
    p.code (p.first i) = .act (p.val.blocks.get i) (p.last i) := Fin.addCases_left _

@[simp] theorem code_last (p : Routed) (i : Fin p.size) :
    p.code (p.last i) = p.dispatch (p.val.blocks.get i).term (p.bounded i) :=
  Fin.addCases_right _

variable {σ α : Type} {p : Routed} {exec : Graph.Execute Block σ}
  {initial st out : σ} {i j : Nat} {block : Block}

private theorem dispatch_edge {ix : Fin p.size} {term : Term}
    (ok : term.routed p.size = true) (link : p.code (p.last ix) = p.dispatch term ok)
    (go : Next term j) (st : σ) :
    ∃ dest : Fin p.size, dest.val = j ∧
      Graph.Edge p.code exec (p.last ix) st (p.first dest) st := by
  cases go with
  | jump j => exact ⟨⟨j, of_decide_eq_true ok⟩, rfl, .yes link⟩
  | @yes cond _ b =>
    have h : j < p.size ∧ b < p.size := of_decide_eq_true ok
    exact ⟨⟨j, h.1⟩, rfl, .yes link⟩
  | @no cond a _ =>
    have h : a < p.size ∧ j < p.size := of_decide_eq_true ok
    exact ⟨⟨j, h.2⟩, rfl, .no link⟩

/-- A raw execution can be replayed in the graph with the same state, even
when a backward jump revisits a block under another incoming layout. -/
theorem simulate (ran : Arrives p.val exec initial i st) :
    ∃ ix : Fin p.size, ix.val = i ∧
      Graph.Reach p.code exec (p.first p.entry) initial (p.first ix) st := by
  induction ran with
  | entry => exact ⟨p.entry, rfl, .start⟩
  | @follow i st block out j _ found done go ih =>
    obtain ⟨ix, rfl, prev⟩ := ih
    have h : p.val.blocks.get ix = block := by simpa [List.get_eq_getElem] using found
    subst block
    obtain ⟨dest, eq, edge⟩ := dispatch_edge (exec := exec) (p.bounded ix) (p.code_last ix) go out
    exact ⟨dest, eq, .more (.more prev (.act (p.code_first ix) done)) edge⟩

variable [DecidableEq α] {abs : Graph.Execute Block α} {ready : σ → Bool} {done : α → Bool}
  {forget : σ → α} {cert : Graph.Certificate α (p.size + p.size)}

/-- Every arrival in the original graph can fetch and execute its actual
block. The certificate supplies no assumptions about which branch is taken. -/
theorem progress (sim : Graph.Erasure exec abs ready done forget)
    (ok : Graph.validate p.code abs done cert (p.first p.entry) (forget initial) = true)
    (ran : Arrives p.val exec initial i st) :
    ∃ block out, p.val.blocks[i]? = some block ∧ exec block st = some out := by
  obtain ⟨ix, rfl, prev⟩ := simulate ran
  have good := Graph.progress sim ok prev
  rcases good with ⟨next, out, edge⟩ | ⟨_, terminal, _⟩ | trap
  · cases edge with
    | act link step =>
      simp only [code_first, Graph.Block.act.injEq] at link
      exact ⟨_, out, by simp [← link.1], step⟩
    | yes link | no link => simp at link
  · simp at terminal
  · simp at trap

/-- A concrete return or raise satisfies the checker’s exit condition. -/
theorem clean (sim : Graph.Erasure exec abs ready done forget)
    (ok : Graph.validate p.code abs done cert (p.first p.entry) (forget initial) = true)
    (ran : Arrives p.val exec initial i st) (found : p.val.blocks[i]? = some block)
    (step : exec block st = some out)
    (terminal : (∃ t, block.term = .ret t) ∨ (∃ row t, block.term = .raise row t)) :
    ready out = true := by
  obtain ⟨ix, rfl, prev⟩ := simulate ran
  have eq : p.val.blocks.get ix = block := by simpa [List.get_eq_getElem] using found
  subst block
  have last := Graph.Reach.more prev (.act (p.code_first ix) step)
  suffices ∀ term (h : term.routed p.size = true),
      p.code (p.last ix) = p.dispatch term h →
      ((∃ t, term = .ret t) ∨ (∃ row t, term = .raise row t)) → ready out = true from
    this _ (p.bounded ix) (p.code_last ix) terminal
  intro term h transfer ending
  rcases ending with ⟨t, rfl⟩ | ⟨row, t, rfl⟩
  · exact Graph.clean_exit sim ok last (tag := .success) transfer
  · exact Graph.clean_exit sim ok last (tag := .failure) transfer

end Routed
end Blood.Compiler
