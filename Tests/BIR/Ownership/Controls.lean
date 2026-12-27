import Tests.BIR.Ownership.Fixtures

namespace Blood.Compiler.BIR.Ownership.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Compiler.Ownership (Duties)

/-- A real module and graph selected by both external names. -/
structure Example where
  /-- Original decoded module. -/
  program : Wire.Module
  /-- Single linked definition. -/
  fn : Wire.Function
  /-- Checked control-flow graph. -/
  graph : Body
  /-- Independent cleanup contract. -/
  duty : Duties

/-- Read the native input again so no malformed test can pass by omission. -/
def exampleNamed (name : String) : Option Example := do
  let rows ← Wire.artifacts input
  let a ← rows.find? (·.name == name)
  let m ← Wire.decode .library a.bytes
  let [f] := m.functions | none
  let graph ← original.lookup name
  let (duty, _) ← contracts.lookup name
  return ⟨m, f, graph, duty⟩

/-- Controls at the byte, lift and flow boundaries. Require the altered
bytes to decode and pass all structural layout checks. -/
def Example.structural (e : Example) (f : Wire.Function) (g : Body) (d : Duties) : Bool :=
  let raw := (Wire.envelope .library).pack {e.program with functions := [f]}
  (Wire.check .library raw).isSome && (link raw g d 64).isNone

/-- Reach the flow checker with matching operands and a well-typed
graph. A rejected layout or an inconsistent projection cannot pass. -/
def Example.flow (e : Example) (f : Wire.Function) (g : Body) (d : Duties) : Bool :=
  let m := {e.program with functions := [f]}
  e.structural f g d && g.typed && (Storage.read m f).any fun frame =>
    (f.code.blocks.mapM frame.block).any fun cs =>
      let x := Compiler.Ownership.Subject.plain (frame.body cs (claims g))
      corresponds frame cs g && Compiler.Ownership.signature x &&
        (Compiler.Ownership.verify x d 64).isNone

/-- An instruction edit retains every ordinal, including those in the
two parallel sets of per-instruction tables. -/
def edit (f : Wire.Function) (block pos : Nat) (change : Wire.Instruction → Wire.Instruction) :
    Wire.Function :=
  {f with code.blocks := f.code.blocks.modify block fun b =>
    {b with insts := b.insts.modify pos change}}

private def overwrite (i : Wire.Instruction) : Wire.Instruction :=
  {i with ownership := some (.fill (.root ⟨⟨0⟩, []⟩) (.consume ⟨0⟩))}

private def emptyRelease (i : Wire.Instruction) : Wire.Instruction :=
  {i with ownership := some (.replace (.root ⟨⟨2⟩, []⟩) (.consume ⟨0⟩))}

/-- Remove both the physical drop and its two associated bookkeeping
rows, without changing the source graph, instruction numbering or ABI. -/
private def abandoned (f : Wire.Function) : Wire.Function :=
  {f with
    code.blocks := f.code.blocks.map fun b => {b with insts := b.insts.dropLast}
    counted.blocks := f.counted.blocks.map fun b => {b with insts := b.insts.dropLast}
    frames.blocks := f.frames.blocks.map fun b => {b with insts := b.insts.dropLast}}

/-- Erasing a release and adding a spurious one both fail even with
the corresponding ownership witness and full graph correspondence. -/
theorem wrong_destination :
    (exampleNamed "editAndLend").any (fun e =>
      e.flow (edit e.fn 0 1 overwrite) e.graph .transfer) = true ∧
    (exampleNamed "strSwap").any (fun e =>
      e.flow (edit e.fn 0 1 emptyRelease) e.graph e.duty) = true ∧
    (exampleNamed "discard").any (fun e =>
      e.flow (abandoned e.fn) e.graph .transfer) = true := by decide +kernel

/-- Replacing the very string that backs the saved view. Make slot 0
mutable and adjust both the physical target and the change summary.
Even the destructor order agrees. The saved handle is now stale. -/
private def stale (e : Example) : Bool :=
  let code := e.fn.code
  let target : Wire.Place := ⟨⟨0⟩, []⟩
  let f := edit e.fn 0 7 fun i =>
    {i with op := .store target ⟨5⟩, ownership := some (.replace (.root target) (.consume ⟨5⟩))}
  let modified := {f with
    code.params := code.params.modify 0 fun p => {p with mode := .inout}
    code.slots := code.slots.modify 0 fun p => {p with kind := .paramInout}}
  let graph := {e.graph with
    binders := [.mut, .mut, .move]
    changes := [[⟨0, []⟩], [], []]
    blocks := e.graph.blocks.map fun b => {b with ops := b.ops.set 7 (.fill (slot 0) 5)}}
  e.flow modified graph (.scheduled { direct := [slot 0] })

/-- Keep the branch graph and wire in agreement about a second use
of a register whose string was already moved to another slot. -/
private def twice (e : Example) : Bool :=
  let f := edit e.fn 2 6 fun i =>
    let target : Wire.Place := ⟨⟨4⟩, []⟩
    {i with op := .store target ⟨1⟩, ownership := some (.fill (.root target) (.consume ⟨1⟩))}
  let g := {e.graph with blocks := e.graph.blocks.modify 2 fun b =>
    {b with ops := b.ops.set 7 (.fill (temp 7) 1)}}
  e.flow f g e.duty

theorem lifetime :
    (exampleNamed "borrowAndWrite").any stale = true ∧
    (exampleNamed "strSwapWhen").any twice = true := by decide +kernel

/-- The same raw operands still have to meet the independently stated
exit obligation and the graph's own lender claims. -/
theorem wrong_claims :
    (exampleNamed "borrowAndWrite").any (fun e =>
      e.flow e.fn e.graph (.scheduled {direct := [slot 2]})) = true ∧
    (exampleNamed "twoElements").any (fun e =>
      e.flow e.fn {e.graph with origins := [[⟨[], .view, [.held 0 []]⟩]]} .transfer) = true ∧
    (exampleNamed "expose").any (fun e =>
      e.flow e.fn {e.graph with origins := [[⟨[], .mut, [.storage 0 []]⟩]]} .transfer) = true := by
  decide +kernel

end Blood.Compiler.BIR.Ownership.Tests
