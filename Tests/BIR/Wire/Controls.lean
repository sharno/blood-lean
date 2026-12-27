import Tests.BIR.Wire.Fixtures

namespace Blood.Compiler.BIR.Wire.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Codec

-- Exact widths, canonical encodings and preservation of following fields.
example : word.read [0x80, 1, 77] = some (128, [77]) ∧
    word.decode [255, 255, 255, 255, 255, 255, 255, 255, 255, 1] =
      some 18446744073709551615 ∧
    small.decode [255, 255, 255, 255, 15] = some 4294967295 := by decide +kernel

example : [[], [128], [128, 0], [129, 0], [255, 255, 255, 255, 255, 255, 255, 255, 255, 2],
    [128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 1]].all
    (fun data => (word.decode data).isNone) = true ∧
    (small.decode [128, 128, 128, 128, 16]).isNone = true := by decide +kernel

example : flag.decode [2] = none ∧ text.decode [1, 255] = none ∧
    text.decode [2, 0xc3, 0xa9] = some "é" ∧ word.optional.decode [2, 9] = none ∧
    (effect.decode [14]).isNone = true ∧ (operation.decode [255, 1]).isNone = true ∧
    (terminator.decode [4, 15, 0]).isNone = true := by decide +kernel

-- An understated frame cannot read through to the next field. An
-- overstated one must not silently discard padding.
example : word.framed.read [1, 128, 1] = none ∧ word.framed.read [2, 7, 0] = none ∧
    word.framed.read [2, 128, 1, 9] = some (128, [9]) ∧
    word.vector.read [255, 255, 255, 255, 15, 1] = none := by decide +kernel

example : run.decode [3] = none ∧
    (blockState.decode [0, 2, 1, 1, 0]).isNone = true ∧
    (blockState.decode [0, 2, 1, 4, 0]).map (fun b => expand b.entry) =
      some [.init, .uninit, .uninit] := by decide +kernel

example : ["", "x 01", "z 0\n", "z 0z\n", "x 01\nx 02\n", "x 00 01\n", " 01\n"].all
    (fun s => (artifacts s).isNone) = true := by decide +kernel

private def edits (src : Bytes) : List Bytes :=
  [src.set 0 0, src.set 4 29, src.set 4 32, src.set 5 255, src.set 30 1,
    src.set 32 1, src.set 34 1, src.set 35 1, src.dropLast, src ++ [0]]

/-- All twelve native outputs are sensitive to altered envelope fields.
The library and reporting ABIs cannot be interchanged. -/
theorem malformed :
    (artifacts input).any (fun rows => rows.all fun row =>
      (Wire.decode .report row.bytes).isNone &&
      (edits row.bytes).all (fun bytes => (Wire.decode .library bytes).isNone)) = true :=
  by decide +kernel

end Blood.Compiler.BIR.Wire.Tests
