import Blood.Compiler.Control

/-! Direct checking of state invariants on raw compiler graphs. These
machines already have decidable states, so the graph simulation uses the
identity map. Postconditions can inspect the exact exit row and operand. -/
namespace Blood.Compiler

variable {σ : Type} [DecidableEq σ]

/-- Check a postcondition at each reachable dispatch, after instructions. -/
def Routed.posts (p : Routed) (post : Term → σ → Bool)
    (c : Graph.Certificate σ (p.size + p.size)) : Bool :=
  (List.finRange p.size).all fun i => (c (p.last i)).all (post (p.val.blocks.get i).term)

/-- Inductive proof of progress and a terminator-dependent postcondition. -/
structure Flow (b : Body) (exec : Graph.Execute Block σ) (start : σ) (post : Term → σ → Bool) where
  /-- Entry point and successor ordinals are defined. -/
  routed : b.routed = true
  /-- States at every label, including pre- and post-instruction phases. -/
  cert : Graph.Certificate σ (b.blocks.length + b.blocks.length)
  /-- The state sets contain the initial state and are closed under stepping. -/
  valid : let p : Routed := ⟨b, routed⟩
          Graph.validate p.code exec (fun _ => true) cert (p.first p.entry) start = true
  /-- The exact terminator obligations hold for each candidate state. -/
  outputs : Routed.posts ⟨b, routed⟩ post cert = true

namespace Flow

/-- Propose an invariant, then check every transition and postcondition. -/
def certify (b : Body) (exec : Graph.Execute Block σ) (start : σ) (post : Term → σ → Bool)
    (fuel : Nat) : Option (Flow b exec start post) := do
  if h : b.routed then
    let p : Routed := ⟨b, h⟩
    let c ← Graph.certify p.code exec (fun _ => true) (p.first p.entry) start fuel
    if ok : p.posts post c.val then return ⟨h, c.val, c.property, ok⟩
    else none
  else none

variable {b : Body} {exec : Graph.Execute Block σ} {start st out : σ}
  {post : Term → σ → Bool} {pc : Nat} {block : Block}

private theorem identitySim {τ : Type} (action : Graph.Execute Block τ) :
    Graph.Erasure action action (fun _ => true) (fun _ => true) id where
  op cmd x := by simp
  exit _ := rfl

theorem progress (ok : Flow b exec start post) (ran : Arrives b exec start pc st) :
    ∃ blk next, b.blocks[pc]? = some blk ∧ exec blk st = some next :=
  Routed.progress (p := ⟨b, ok.routed⟩) (identitySim exec) ok.valid ran

theorem checked (ok : Flow b exec start post) (ran : Arrives b exec start pc st)
    (found : b.blocks[pc]? = some block) (step : exec block st = some out) :
    post block.term out = true := by
  let p : Routed := ⟨b, ok.routed⟩
  obtain ⟨ix, rfl, prev⟩ := Routed.simulate (p := p) ran
  have h : b.blocks.get ix = block :=
    Option.some.inj ((List.getElem?_eq_getElem ix.isLt).symm.trans found)
  subst block
  have last := Graph.Reach.more prev (.act (p.code_first ix) step)
  have member := Graph.preservation (identitySim exec) ok.valid last
  have holds := ok.outputs
  simp only [Routed.posts, List.all_eq_true] at holds
  exact holds ix (List.mem_finRange ix) _ member

end Flow
end Blood.Compiler
