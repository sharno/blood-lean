import Blood.Compiler.Region.Step

/-! A checked invariant covers every path of a real arena graph. The
instruction-prefix theorem below connects a raw slice access directly to
a matching dynamic provider, without assuming that the access succeeded. -/
namespace Blood.Compiler.Region

/-- The boundary currently accepts only shared scalar inputs and scalar
results. In particular an arena-backed slice cannot escape as the result. -/
def boundary (b : Body) : Bool :=
  b.types[b.result]?.any Ty.bits &&
    (List.range b.binders.length).all fun i =>
      b.binders[i]? == some .view && (b.typeOf (slot i)).any Ty.bits

/-- A call starts with no provider in the local activation and one slot
per formal argument. -/
def initial (b : Body) : State Ticket :=
  ⟨[], (List.range b.binders.length).map fun i => (.local i, .bits)⟩

/-- A typed, closed invariant over the compiler's block and operand numbers. -/
structure Verified (b : Body) where
  /-- Structural types and effects. -/
  typed : b.typed = true
  /-- The supported calling convention. -/
  interfaceOK : boundary b = true
  /-- Valid entry and successors. -/
  routed : b.routed = true
  /-- Proposed invariant on entry and dispatch states. -/
  cert : Graph.Certificate (State Unit) (b.blocks.length + b.blocks.length)
  /-- The checker proves every successor and every exit obligation. -/
  valid : let p : Routed := ⟨b, routed⟩
          Graph.validate p.code (block checker) closed cert
            (p.first p.entry) (initial b).erase = true

/-- Generate a proof-carrying certificate. Fuel bounds search alone. -/
def verify (b : Body) (fuel : Nat) : Option (Verified b) := do
  if h : b.typed then
    if inputs : boundary b then
      have routed : b.routed = true := by
        simp only [Body.typed, Bool.and_eq_true] at h
        exact h.1.1.1.1.1
      let p : Routed := ⟨b, routed⟩
      let c ← Graph.certify p.code (block checker) closed (p.first p.entry) (initial b).erase fuel
      return ⟨h, inputs, routed, c.val, c.property⟩
    else none
  else none

variable {b : Body} {pc : Nat} {s mid out : State Ticket} {blk : Block}

/-- Reachability uses only concrete steps of the raw graph. -/
abbrev At (b : Body) := Arrives b (block runtime) (initial b)

/-- Even on a back edge, a concrete activation has a next block and can
execute all its lifetime actions without becoming stuck. -/
theorem Verified.progress (ok : Verified b) (atBlock : At b pc s) :
    ∃ next after, b.blocks[pc]? = some next ∧ block runtime next s = some after :=
  Routed.progress (p := ⟨b, ok.routed⟩) erasure ok.valid atBlock

private theorem full_run (ok : Verified b) (atBlock : At b pc s)
    (found : b.blocks[pc]? = some blk) :
    ∃ after, run runtime blk.ops s = some after ∧ available blk.term after = true := by
  obtain ⟨_, after, find, ran⟩ := ok.progress atBlock
  cases find.symm.trans found
  exact ⟨after, Option.filter_eq_some_iff.mp ran⟩

/-- All instructions after any executed prefix can take their next step.
No liveness hypothesis about that instruction is needed. -/
theorem Verified.prefix_step (ok : Verified b) (atBlock : At b pc s)
    (found : b.blocks[pc]? = some blk) {before after : List Op} {op : Op}
    (position : blk.ops = before ++ op :: after)
    (reached : run runtime before s = some mid) :
    ∃ action next, decode op = some action ∧ step runtime action mid = some next := by
  obtain ⟨final, ran, _⟩ := full_run ok atBlock found
  rw [position] at ran
  simp only [run, List.foldlM_append, List.foldlM_cons, Option.bind_eq_bind] at reached ran
  rw [reached] at ran
  cases dec : decode op with
  | none => simp [dec] at ran
  | some a =>
    cases h : step runtime a mid with
    | none => simp [dec, h] at ran
    | some st => exact ⟨a, st, rfl, h⟩

/-- At each indexed read the actual handle in memory carries the ticket
of a currently active provider, even after revisiting a lexical site. -/
theorem Verified.live_access (ok : Verified b) (atBlock : At b pc s)
    (found : b.blocks[pc]? = some blk) {before after : List Op}
    {dst index : Nat} {r : Root} {how : Use}
    (position : blk.ops = before ++ .read dst ⟨⟨r, [.index index]⟩, how, .copy⟩ :: after)
    (reached : run runtime before s = some mid) :
    mid.read (.temp index) = some .bits ∧
      ∃ i t, mid.slots.lookup r = some (.slice i t) ∧ mid.stack.lookup i = some t := by
  obtain ⟨a, next, decoded, ran⟩ := ok.prefix_step atBlock found position reached
  change some (Action.get dst r index) = some a at decoded
  cases decoded
  simp only [step] at ran
  split at ran
  · rename_i active
    obtain ⟨bits, valid⟩ := Bool.and_eq_true_iff.mp active
    refine ⟨of_decide_eq_true bits, ?_⟩
    unfold State.slice at valid
    split at valid <;> try contradiction
    rename_i site t read
    obtain ⟨saved, live⟩ := Option.filter_eq_some_iff.mp read
    exact ⟨site, t, saved, of_decide_eq_true live⟩
  · contradiction

/-- All normal returns leave the provider stack empty and supply an
initialized scalar of the declared result type. -/
theorem Verified.returned (ok : Verified b) (atBlock : At b pc s)
    (found : b.blocks[pc]? = some blk) {t : Nat} (ret : blk.term = .ret t)
    (done : block runtime blk s = some out) :
    out.stack = [] ∧ out.read (.temp t) = some .bits ∧ b.temps[t]? = some b.result ∧
      b.types[b.result]?.any Ty.bits = true := by
  have ended := Routed.clean (p := ⟨b, ok.routed⟩) erasure ok.valid atBlock found done
    (.inl ⟨t, ret⟩)
  have avail := (Option.filter_eq_some_iff.mp done).2
  rw [ret] at avail
  exact ⟨List.isEmpty_iff.mp ended, of_decide_eq_true avail, (typed_return ok.typed found ret).1,
    (Bool.and_eq_true_iff.mp ok.interfaceOK).1⟩

end Blood.Compiler.Region
