import Blood.Compiler.Callback.Safety

/-! Connect the executable plan back to the raw uses and call instructions.
Even equal-typed captured variables cannot be silently permuted. -/
namespace Blood.Compiler.Callback

/-- The operands a literal may use to borrow its enclosing formals. -/
def site (i : Nat) : Site := ⟨slot i, .view, .read⟩

private theorem capture_site {s : Site} {i : Nat} (ok : capture s = some i) : s = site i := by
  unfold capture at ok
  split at ok <;> try contradiction
  cases ok
  rfl

theorem capture_order {sites : List Site} {ids : List Nat}
    (ok : sites.mapM capture = some ids) : sites = ids.map site := by
  induction sites generalizing ids with
  | nil =>
    cases ok
    rfl
  | cons s ss ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨i, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨js, rest, result⟩ := Option.bind_eq_some_iff.mp more
    cases result
    rw [capture_site first, ih rest]
    rfl

/-- The driver declaration must be the unique target of the actual
resolver slot. Its projected contract must agree with the call record. -/
theorem resolve_exact {program : List Procedure} {owner : Decl} {call : Call}
    {proc : Procedure} (ok : resolve program owner call = some proc) :
    owner.slots[call.target]? = some proc.outer.row ∧ proc ∈ program ∧
    call.contract = proc.outer.body.contract ∧ call.modes = proc.outer.body.binders := by
  unfold resolve at ok
  obtain ⟨row, slotEq, fetched⟩ := Option.bind_eq_some_iff.mp ok
  split at fetched <;> try contradiction
  rename_i selected shape
  simp only [guard] at fetched
  split at fetched <;> try contradiction
  rename_i good
  cases fetched
  have member : proc ∈ program.filter (fun d => d.outer.row == row) := by simp [shape]
  obtain ⟨mem, matchRow⟩ := List.mem_filter.mp member
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  exact ⟨by rwa [eq_of_beq matchRow], mem, good⟩

/-- The client has exactly one synchronous call. Its callback operand
is the constructed closure, with no intervening store or extra use. -/
def Client (b : Body) (p : Plan) (literal : Nat) (call : Call) : Prop :=
  ∃ src fnReg dst, src ≠ fnReg ∧ call.args = [.temp src, .temp fnReg] ∧
    b.blocks = [⟨[.read src ⟨slot p.first, .value, .copy⟩,
      .closure fnReg literal (p.captures.map site), .call dst call], .ret dst⟩]

/-- Every use of the callback formal in the selected driver belongs to
the chain. The final value of that chain is the driver's return operand. -/
def Synchronous (b : Body) (p : Plan) : Prop :=
  ∃ src ops result,
    b.blocks = [⟨.read src ⟨slot 0, .value, .copy⟩ :: ops, .ret result⟩] ∧
    Invokes ops src result ∧ ops.length = p.remaining + 1

/-- Reconstruction of both call sites and of the literal selected by the
original closure index. It does not inspect a proposed plan from a user. -/
theorem linked {program : List Procedure} {owner : Procedure} {p : Plan}
    (found : decode program owner = some p) :
    ∃ index lit call proc, Client owner.outer.body p index call ∧
      owner.literals[index]? = some lit ∧ ordered lit p.captures = true ∧ lit.body = p.body ∧
      proc ∈ program ∧ owner.outer.slots[call.target]? = some proc.outer.row ∧
      Synchronous proc.outer.body p := by
  simp only [decode, Option.bind_eq_bind] at found
  split at found <;> try contradiction
  rename_i src first fnReg literal sites dst call result shape
  obtain ⟨_, boundary, tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨proc, resolved, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨count, runs, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨lit, selected, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨ids, caps, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, order, last⟩ := Option.bind_eq_some_iff.mp tail
  cases last
  obtain ⟨row, mem, _⟩ := resolve_exact resolved
  unfold guard at boundary order
  split at boundary <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at good
  split at order <;> try contradiction
  rename_i sorted
  refine ⟨literal, lit, call, proc, ?_, selected, sorted, rfl, mem, row, driver_shape runs⟩
  refine ⟨src, fnReg, dst, good.1.1.1.2, good.2, ?_⟩
  rw [capture_order caps, ← good.1.1.1.1.1.2] at shape
  exact shape

end Blood.Compiler.Callback
