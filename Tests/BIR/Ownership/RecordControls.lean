import Tests.BIR.Ownership.Controls
import Blood.Compiler.BIR.Ownership.Guards

namespace Blood.Compiler.BIR.Ownership.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Require successful byte decoding. A bad field layout or declaration
role must fail the table checks that follow it. -/
private def malformed (m : Wire.Module) : Bool :=
  let raw := (Wire.envelope .library).pack m
  Wire.decode .library raw == some m && (Wire.check .library raw).isNone

private def declarations (e : Example) : Bool :=
  let m := e.program
  let duplicate := {m with records := m.records ++ m.records, order := m.order ++ m.order}
  let absent := {m with records := [], order := []}
  let badType := {m with records := m.records.map fun r =>
    {r with fields := r.fields.modify 0 fun f => {f with ty := ⟨100⟩}}}
  let badNames := {m with records := m.records.map fun r =>
    {r with fields := r.fields.map fun f => {f with name := "a"}}}
  let callee := {m with
    records := m.records.map fun r => {r with ref := m.entry}
    order := [m.entry]
    types := m.types.set 1 (.record m.entry)}
  malformed duplicate && malformed absent && malformed {m with order := []} &&
  malformed badType && malformed badNames && malformed callee

/-- The graph and the executable instruction still specify a word
field, but the actual declaration has been changed to a string. -/
private def badField (e : Example) : Bool :=
  let m := {e.program with records := e.program.records.map fun r =>
    {r with fields := r.fields.modify 1 fun f => {f with ty := ⟨3⟩}}}
  let raw := (Wire.envelope .library).pack m
  (Wire.check .library raw).isSome && (link raw e.graph e.duty 64).isNone &&
    (Storage.read m e.fn).any fun f => (e.fn.code.blocks.mapM f.block).isNone

/-- Neither an undeclared resource nor a bitwise copy of a linear
struct can provide an owned result. -/
private def linearity (e : Example) : Bool :=
  let m := {e.program with records := e.program.records.map fun r => {r with discipline := .plain}}
  let raw := (Wire.envelope .library).pack m
  let copy := edit e.fn 0 0 fun i =>
    let p : Wire.Place := ⟨⟨0⟩, []⟩
    {i with op := .load ⟨0⟩ p, ownership := some (.copy ⟨0⟩ (.root p))}
  let g := {e.graph with blocks := [⟨[.read 0 ⟨slot 0, .value, .copy⟩], .ret 0⟩]}
  (Wire.check .library raw).isSome && (link raw e.graph e.duty 64).isNone &&
    e.structural copy g e.duty && !g.typed

theorem record_controls :
    (exampleNamed "swapPair").any declarations = true ∧
    (exampleNamed "score").any badField = true ∧
    (exampleNamed "linearId").any linearity = true := by decide +kernel

theorem neighboring_field :
    (exampleNamed "writePair").any (fun e =>
      e.flow e.fn e.graph (.scheduled {direct := [⟨.local 0, [.field 0]⟩]})) = true := by
  decide +kernel

private def badGuards (e : Example) : Bool :=
  let invalid := fun (f : Wire.Function) (g : Body) =>
    g.typed && !Countdown.valid f.code.blocks && e.structural f g e.duty
  let change := fun (i : Nat) (term : Wire.Terminator) (graph : Term) =>
    let f := {e.fn with code.blocks := e.fn.code.blocks.modify i fun b => {b with term}}
    let g := {e.graph with blocks := e.graph.blocks.modify i fun b => {b with term := graph}}
    invalid f g
  let two := edit e.fn 3 0 fun i => {i with op := .const ⟨3⟩ (.scalar .u64 2)}
  let g := {e.graph with blocks := e.graph.blocks.modify 3 fun b =>
    {b with ops := b.ops.set 0 (.pure 3 (.bits 2) [] .checked)}}
  change 0 (.jump ⟨3⟩) (.jump 3) &&
    change 1 (.branch ⟨2⟩ ⟨3⟩ ⟨3⟩ none) (.branch 2 3 3) && invalid two g

/-- The proof cannot survive a shortcut past the comparison, a false
edge into the body or a change to the subtraction constant. -/
theorem guard_controls :
    (exampleNamed "scoreWhile").any badGuards = true := by decide +kernel

end Blood.Compiler.BIR.Ownership.Tests
