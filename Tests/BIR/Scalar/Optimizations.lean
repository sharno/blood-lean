import Blood.Scalar.BIR.Validate
import Tests.BIR.Wire.Versions

namespace Blood.Scalar.BIR.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Compiler Compiler.BIR

/-- A change to a real decoded library. Re-encode and validate the
changed bytes, so an ill-formed edit cannot masquerade as a bad guard. -/
private def changed (a : Wire.Artifact) (edit : Wire.Block → Wire.Block) : Option Program := do
  let m ← Wire.decode .library a.bytes
  let [f] := m.functions | none
  let revised := { f with code.blocks := f.code.blocks.map edit }
  read ((Wire.envelope .library).pack { m with functions := [revised] })

private def omitOverflow (i : Wire.Instruction) : Wire.Instruction :=
  if let .binary dst ty .addChecked x y := i.op then
    { i with op := .binary dst ty .addNoWrap x y }
  else i

private def omitDivision (i : Wire.Instruction) : Wire.Instruction :=
  if let .binary dst ty .divChecked x y := i.op then
    { i with op := .binary dst ty .divNonZero x y }
  else i

private def omitBounds (i : Wire.Instruction) : Wire.Instruction :=
  if let .load dst ⟨s, [.index r elem .checked]⟩ := i.op then
    let p : Wire.Place := ⟨s, [.index r elem .proved]⟩
    { i with op := .load dst p, ownership := some (.copy dst (.root p)) }
  else i

private def invert (b : Wire.Block) : Wire.Block :=
  match b.term with
  | .branch cond yes no w => { b with term := .branch cond no yes w }
  | .jump .. | .switch .. | .ret .. | .trap .. | .interrupt .. => b

private def empty : Slice := ⟨0, by decide, Fin.elim0⟩

/-- The checked graph remains identical when a real runtime check is
deleted. The changed program is undefined on this input. -/
private def exposed (rows : List Wire.Artifact) (name : String) (k : ABI)
    (removeCheck : Wire.Instruction → Wire.Instruction) (input : Memory) (trap : LLVM.Answer) : Bool :=
  (rows.find? (·.name == name)).any fun a =>
    (read a.bytes).any fun good =>
    (changed a (fun b => { b with insts := b.insts.map removeCheck })).any fun bad =>
      good.body == bad.body && good.guards k 32 && !bad.guards k 32 &&
      good.eval input 32 == some trap && (bad.eval input 32).isNone

/-- Without the first check, neither an overflowing sum nor the first
read of an empty slice has a defined answer. -/
theorem premature :
    (Wire.artifacts Wire.Tests.input).any (fun rows =>
      exposed rows "sum" .binary omitOverflow (pair (2^64 - 1) 1) .overflow &&
      exposed rows "twiceRead" .slice omitBounds (array empty 0 127) .bounds) = true := by decide +kernel

/-- The v31 writer leaves only the first check. Without that check
there is no proof for the first quotient on zero. A different divisor
cannot reuse a fact about the previous one either. -/
theorem divisor :
    (Wire.artifacts Wire.Tests.input31).any (fun rows =>
      exposed rows "twiceDiv" .binary omitDivision (pair 7 0) .division) = true ∧
    let x : Expr .binary := .var .left
    let y : Expr .binary := .var .right
    proves [.done (.binary .div x y)] (.binary .rem y x) = false ∧
    proves [.done (.binary .rem x y)] (.binary .div y y) = true :=
  by decide +kernel

/-- The presence of a comparison somewhere in the graph is insufficient.
Putting guarded operations on the opposite branch invalidates them. -/
theorem opposite :
    (Wire.artifacts Wire.Tests.input).any (fun rows =>
      ["gap", "clampedTriple", "limitedShift", "residue", "distance"].all fun name =>
        (rows.find? (·.name == name)).any fun a =>
        (changed a invert).any fun p => p.signature.any fun k =>
          (Ownership.verify (.plain p.body) .transfer 128).isSome && !p.guards k 32) = true := by
  decide +kernel

end Blood.Scalar.BIR.Tests
