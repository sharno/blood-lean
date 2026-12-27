import Tests.BIR.Wire.Validation
import Blood.Compiler.BIR.Wire.Sound

namespace Blood.Compiler.BIR.Wire.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def sumModule : Option Module := do
  let rows ← artifacts input
  let row ← rows.find? (fun r => r.name == "sum")
  decode .library row.bytes

private def firstOp (b : Block) (op : Instruction → Instruction) : Block :=
  { b with insts := b.insts.modify 0 op }

private def alterations (m : Module) (f : Function) (b : Block)
    (counts : BlockState) (effects : BlockEffects) : List Module :=
  let body := fun b => { f with code.blocks := [b] }
  let frame := fun e => { f with frames.blocks := [e] }
  let state := fun s => { f with counted.blocks := [s] }
  let change := fun edit => body (firstOp b edit)
  let alternative : Place := ⟨⟨1⟩, []⟩
  let changes : List (Id .slot × Status) := [(⟨1⟩, .init), (⟨0⟩, .uninit)]
  let functions : List Function := [
    -- Both the new access and the old instruction are within bounds.
    change (fun i => { i with ownership := some (.copy ⟨0⟩ (.root alternative)) }),
    change (fun i => { i with op := .load ⟨0⟩ alternative }),
    change (fun i => { i with ownership := none }),
    change (fun i => { i with op := .const ⟨3⟩ .unit, ownership := none }),
    body { b with term := .jump ⟨1⟩ },
    body { b with id := ⟨1⟩ },
    frame { effects with result := some (.consume ⟨2⟩) },
    frame { effects with result := some (.inspect ⟨1⟩) },
    frame { effects with insts := effects.insts.tail },
    frame { effects with edges := [] },
    frame { effects with edges := [[.finish ⟨0⟩]] },
    frame { effects with edges := [[.scopeEnd []]] },
    state { counts with insts := counts.insts.modify 0 fun row => { row with changes } },
    state { counts with dead := [⟨3⟩] },
    state { counts with entry := [⟨4611686018427387903, .init⟩] },
    { f with frames.slots := [.lexical, .ordinary] },
    { f with code.result := ⟨2⟩ },
    { f with header.ref := ⟨1⟩ }]
  [{ m with types := [.slice ⟨0⟩, .scalar .u64] },
   { m with definitions := m.definitions ++ m.definitions, functions := [f, f] },
   { m with entry := ⟨1⟩ },
   { m with functions := [] }] ++ functions.map fun g => { m with functions := [g] }

private def altered : Option (List Module) := do
  let m ← sumModule
  let [f] := m.functions | none
  let [b] := f.code.blocks | none
  let [counts] := f.counted.blocks | none
  let [effects] := f.frames.blocks | none
  return alterations m f b counts effects

/-- All edits preserve the canonical binary grammar, including one
claiming a run of 2^62 slots. The checker rejects each of them. -/
theorem bad_tables :
    altered.any (fun mods => mods.length == 22 && mods.all fun m =>
      let raw := (envelope .library).pack m
      (decode .library raw).isSome && (check .library raw).isNone) = true := by
  decide +kernel

end Blood.Compiler.BIR.Wire.Tests
