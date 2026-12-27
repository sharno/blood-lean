import Tests.BIR.Wire.Versions
import Tests.BIR.Scalar.Exports

namespace Blood.Scalar.BIR.Tests.Current
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Compiler Compiler.BIR

/-- The new lowering uses a single division-by-zero branch. -/
def twiceDiv : LLVM.Function :=
  ⟨"twiceDiv", "ebac85b6cbad371785591b88cdc2ccb4", .binary, .plain,
    [⟨"entry_alloca", [.alloca "slot_0",
        .alloca "slot_1",
        .store (.reg "arg_0") "slot_0",
        .store (.reg "arg_1") "slot_1"],
        .jump "bb_0"⟩,
     ⟨"bb_0", [.load "r_0" "slot_0",
        .load "r_1" "slot_1",
        .compare "dz_0" .eq (.reg "r_1") (.lit 0)],
        .branch "dz_0" "dz_trap_0" "dz_nz_0" .cold⟩,
     ⟨"dz_trap_0", [],
        .trap .division 1⟩,
     ⟨"dz_nz_0", [.binary "r_2" .udiv (.reg "r_0") (.reg "r_1"),
        .load "r_3" "slot_1",
        .binary "r_4" .udiv (.reg "r_2") (.reg "r_3")],
        .ret (.reg "r_4")⟩]⟩

/-- Same source and graph table. The LLVM renderer must reproduce
the complete new file, including all nine unchanged definitions. -/
def files : Batch.Files :=
  { Exports.files with
    ir := include_str "Functions31.ll"
    functions := Exports.files.functions.map fun f =>
      if f.name = twiceDiv.name then twiceDiv else f }

/-- The source, checked graphs, v31 BIR and actual LLVM definitions
give identical values and traps on all arguments. -/
theorem exports :
    ∃ rows ts, libraryRows Wire.Tests.input31 = some rows ∧
      Certified ⟨128, 32, 64⟩ files rows ts := batch (by decide +kernel)

end Blood.Scalar.BIR.Tests.Current
