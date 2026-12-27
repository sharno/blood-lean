import Tests.BIR.Ownership.Controls

namespace Blood.Compiler.BIR.Ownership.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Keep a proof-specialized slice but change the start offset.
On an empty string, the new interval is out of bounds. -/
private def offset (e : Example) : Bool :=
  let f := edit e.fn 0 0 fun i => {i with op := .const ⟨0⟩ (.scalar .u64 1)}
  let g := {e.graph with blocks := e.graph.blocks.map fun b =>
    {b with ops := b.ops.set 0 (.pure 0 (.bits 1) [] .checked)}}
  let runtime := edit f 0 4 fun i => {i with op := .strSlice ⟨4⟩ ⟨3⟩ ⟨0⟩ ⟨2⟩ .checked}
  let checked := (Wire.envelope .library).pack {e.program with functions := [runtime]}
  e.structural f g e.duty && (link checked g e.duty 64).isSome

/-- Remove the dynamic subscript check from both the instruction
and the ownership action. No range evidence is supplied. -/
private def uncheckedIndex (e : Example) : Bool :=
  let p : Wire.Place := ⟨⟨0⟩, [.index ⟨0⟩ ⟨2⟩ .proved]⟩
  let f := edit e.fn 0 1 fun i =>
    {i with op := .load ⟨1⟩ p, ownership := some (.copy ⟨1⟩ (.root p))}
  e.structural f e.graph e.duty

/-- Assign the loan of the length operand to the result slice.
All register, slot and loan numbers remain in range. -/
private def wrongLoan (e : Example) : Bool :=
  let f := {e.fn with frames.regs := e.fn.frames.regs.set 4 (.borrowed ⟨1⟩)}
  e.structural f e.graph e.duty

/-- Convert the result register and its return-use annotation together.
The copy instruction still forwards a shared handle. -/
private def manufactured (e : Example) : Bool :=
  let f := {e.fn with
    frames.regs := [.owned]
    frames.blocks := e.fn.frames.blocks.map fun b => {b with result := some (.consume ⟨0⟩)}}
  e.structural f e.graph e.duty

/-- The explicit-events fragment cannot silently discard a lifetime event. -/
private def hidden (e : Example) : Bool :=
  let f := {e.fn with frames.blocks :=
    e.fn.frames.blocks.map fun b => {b with edges := [[.finish ⟨2⟩]]}}
  e.structural f e.graph e.duty

theorem guards :
    (exampleNamed "expose").any offset = true ∧
    (exampleNamed "sliceLoan").any uncheckedIndex = true := by decide +kernel

theorem modes :
    (exampleNamed "expose").any wrongLoan = true ∧
    (exampleNamed "identity").any manufactured = true ∧
    (exampleNamed "expose").any hidden = true := by decide +kernel

/-- Even synchronized changes to the outer name and graph name cannot
replace the internal entry name. -/
private def renamed : Bool := (exampleNamed "identity").any fun e =>
  let m := {e.program with names := [(e.program.entry, "passStr")]}
  let a : Wire.Artifact := ⟨"identity", (Wire.envelope .library).pack m⟩
  (link a.bytes e.graph e.duty 64).isSome &&
    !accepts ("identity", e.duty, .straight ⟨.loan (.held (slot 0)), []⟩) (("identity", e.graph), a)

theorem matching :
    renamed = true ∧ validate original.dropLast input = false ∧
    validate (original ++ original) input = false ∧
    validate original.reverse input = false ∧ validate original (input ++ input) = false := by
  decide +kernel

/-- A premature stop, an edge skipping the conditional, and a path
continuing past a return all fail. Exchanging the expected outgoing
identities fails on both real paths. -/
private def routes (e : Example) : Bool :=
  let bytes := (Wire.envelope .library).pack e.program
  (link bytes e.graph e.duty 64).any fun v =>
    let p := v.program
    let wrong : Routes :=
      .branch ⟨.owner (slot 1), [(slot 0, slot 1)]⟩ ⟨.owner (slot 0), [(slot 0, slot 0)]⟩
    (finish p []).isNone && (finish p [4]).isNone && (finish p [2, 4, 4]).isNone &&
    wrong.cases.all fun (path, expect) =>
      (finish p path).any fun (out, r) => !expect.matches out r

theorem rejected_routes : (exampleNamed "strSwapWhen").any routes = true := by
  decide +kernel

end Blood.Compiler.BIR.Ownership.Tests
