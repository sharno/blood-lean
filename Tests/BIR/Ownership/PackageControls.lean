import Tests.BIR.Ownership.Controls
import Blood.Compiler.BIR.Ownership.SharedFields

namespace Blood.Compiler.BIR.Ownership.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Preserve wire validity and the types at every used register. Alter
the view element only in the declaration's independently numbered slot. -/
private def elementMismatch (e : Example) : Bool :=
  let m := {e.program with types := e.program.types.set 6 (.view ⟨0⟩)}
  let raw := (Wire.envelope .library).pack m
  (Wire.check .library raw).isSome && (link raw e.graph e.duty 64).isNone &&
    (Storage.read m e.fn).any fun f => (e.fn.code.blocks.mapM f.block).isNone

/-- The physical constructor cannot redirect the nominal reference,
omit an operand, or create a linear package without an owner. -/
private def constructorMismatch (e : Example) : Bool :=
  let make := fun ref args => edit e.fn 0 2 fun i => {i with op := .make ⟨2⟩ ref args}
  let linear := {e.program with records := e.program.records.map fun d =>
    {d with discipline := .linear}}
  let raw := (Wire.envelope .library).pack linear
  e.structural (make e.program.entry [⟨0⟩, ⟨1⟩]) e.graph e.duty &&
    e.structural (make ⟨1⟩ [⟨0⟩]) e.graph e.duty &&
    (Wire.check .library raw).isSome && (link raw e.graph e.duty 64).isNone

/-- Swap the actual inputs in both the graph and the module. The two
correct lenders are no longer at their claimed result positions. -/
private def transposed (e : Example) : Bool :=
  let f := edit e.fn 0 2 fun i => {i with op := .make ⟨2⟩ ⟨1⟩ [⟨1⟩, ⟨0⟩]}
  let g := {e.graph with blocks := e.graph.blocks.modify 0 fun b =>
    {b with ops := b.ops.set 2 (.make 2 (.record 3 [2, 2]) [1, 0])}}
  e.flow f g e.duty

theorem layout_controls :
    (exampleNamed "bundle").any elementMismatch = true ∧
    (exampleNamed "bundle").any constructorMismatch = true := by decide +kernel

theorem package_origins :
    (exampleNamed "bundle").any transposed = true ∧
    (exampleNamed "bundle").any (fun e =>
      e.flow e.fn {e.graph with origins := e.graph.origins.map (·.take 1)} e.duty) = true := by
  decide +kernel

/-- The physical drop clears slot three but leaves its copy in register
four. A second drop without a new installation must fail. -/
private def viewLifetime (e : Example) : Bool :=
  let bytes := (Wire.envelope .library).pack e.program
  (link bytes e.graph e.duty 64).any fun v =>
    (replay v.program [2, 4] 3).any fun before =>
    (replay v.program [2, 4] 4).any fun after =>
      let loan := Cell.loan (.held (slot 1)) (α := Place)
      let endOp := Op.scopeEnd [3]
      before.state.store.lookup (slot 3) == some loan &&
        after.state.store.lookup (slot 3) == some .hole &&
        after.state.store.lookup (temp 4) == some loan &&
        Representation.active before.state endOp &&
        !Representation.active after.state endOp &&
        after.state.history == before.state.history

theorem view_expiration : (exampleNamed "packChoice").any viewLifetime = true := by
  decide +kernel

end Blood.Compiler.BIR.Ownership.Tests
