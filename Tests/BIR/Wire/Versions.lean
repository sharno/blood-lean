import Tests.BIR.Wire.Validation

namespace Blood.Compiler.BIR.Wire.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- All twelve linked outputs of Blood de1daa01, in probe order. -/
def input31 := include_str "Modules31.hex"

/-- Validate both the version and the layout, including counted
ownership, frame witnesses and the internal export names. -/
def checkedVersions (v : Version) (s : String) : Bool :=
  (artifacts s).any fun rows => rows.map Artifact.name == names &&
    rows.all fun a => (check .library a.bytes).any fun c =>
      c.program.version == v && c.program.names == [(c.program.entry, a.name)] &&
      c.program.target == "x86_64-unknown-linux-gnu"

theorem version31 : checkedVersions .v31 input31 = true := by decide +kernel

private def erase (m : Module) : Payload :=
  { m.toPayload with functions := m.functions.map fun f =>
    { f with code.slots := f.code.slots.map fun s => { s with presLocal := none } } }

private def restoreCheck (i : Instruction) : Instruction :=
  if let .binary d t .divNonZero l r := i.op then
    { i with op := .binary d t .divChecked l r }
  else i

private def restore (m : Payload) : Payload :=
  { m with functions := m.functions.map fun f =>
    { f with code.blocks := f.code.blocks.map fun b =>
      { b with insts := b.insts.map restoreCheck } } }

/-- After removing only the new presentation-local metadata, eleven
payloads are identical, down to their origins and ownership frames.
The remaining one changes the instruction for the second division. -/
private def sameExceptDivision (a b : Artifact) : Bool :=
  a.name == b.name &&
    (decode .library a.bytes).any fun old =>
    (decode .library b.bytes).any fun fresh =>
      old.version == .v30 && fresh.version == .v31 &&
      let p := erase fresh
      if a.name == "twiceDiv" then old.toPayload != p && old.toPayload == restore p
      else old.toPayload == p

theorem differences :
    (artifacts input).any (fun as' => (artifacts input31).any fun bs =>
      Layout.aligned sameExceptDivision as' bs) = true := by decide +kernel

/-- No version is guessed from the payload. An unknown tag is
rejected, and v31 slots cannot be read using the old layout. -/
theorem wrong_version :
    (artifacts input31).any (fun rows => rows.all fun a =>
      (decode .library (a.bytes.set 4 32)).isNone &&
      ((decode .library (a.bytes.set 4 30)).isSome == (a.name == "constant"))) = true :=
  by decide +kernel

end Blood.Compiler.BIR.Wire.Tests
