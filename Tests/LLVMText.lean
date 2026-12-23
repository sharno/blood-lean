import Blood.LLVM.Syntax

namespace Blood.LLVM.Sample

private def unary : Block :=
  ⟨"entry_alloca", [.alloca "slot_0", .store (.reg "arg_0") "slot_0"], .jump "bb_0"⟩

private def binary : Block :=
  ⟨"entry_alloca", [.alloca "slot_0", .alloca "slot_1", .store (.reg "arg_0") "slot_0",
    .store (.reg "arg_1") "slot_1"], .jump "bb_0"⟩

private def inputs : List Inst := [.load "r_0" "slot_0", .load "r_1" "slot_1"]

/-- Unchecked modular addition. -/
def wrapped : Function :=
  ⟨"wrapped", "724616857f7ac4634c1ba1d42e8118a4", .unary, .pure,
    [unary, ⟨"bb_0", [.load "r_1" "slot_0", .binary "r_2" (.arith .add .modular) (.reg "r_1") (.lit 1)],
      .ret (.reg "r_2")⟩]⟩

/-- Unsigned addition through the checked intrinsic. -/
def checkedAdd : Function :=
  ⟨"checkedAdd", "4f2a809baf6aa0b5492721aa003154fa", .unary, .plain,
    [unary, ⟨"bb_0", [.load "r_1" "slot_0", .checked "ovp_0" .add (.reg "r_1") (.lit 1),
        .extract "ovb_0" "ovp_0" .carry], .branch "ovb_0" "ov_trap_0" "ov_ok_0" .cold⟩,
      ⟨"ov_trap_0", [], .trap .overflow 0⟩,
      ⟨"ov_ok_0", [.extract "r_2" "ovp_0" .sum], .ret (.reg "r_2")⟩]⟩

/-- Checked unsigned division. -/
def quotient : Function :=
  ⟨"quotient", "0168b36758005fcba860aa9e9ccadaae", .binary, .plain,
    [binary, ⟨"bb_0", inputs ++ [.compare "dz_0" .eq (.reg "r_1") (.lit 0)],
        .branch "dz_0" "dz_trap_0" "dz_nz_0" .cold⟩,
      ⟨"dz_trap_0", [], .trap .division 0⟩,
      ⟨"dz_nz_0", [.binary "r_2" .udiv (.reg "r_0") (.reg "r_1")], .ret (.reg "r_2")⟩]⟩

/-- Checked shift followed by a bitwise operation. -/
def shifted : Function :=
  ⟨"shifted", "39474e86d1fc96b37ed04cc30c892a4d", .binary, .plain,
    [binary, ⟨"bb_0", inputs ++ [.compare "sho_0" .uge (.reg "r_1") (.lit 64)],
        .branch "sho_0" "sh_trap_0" "sh_ok_0" .cold⟩,
      ⟨"sh_trap_0", [], .trap .shift 1⟩,
      ⟨"sh_ok_0", [.binary "r_2" .shl (.reg "r_0") (.reg "r_1"), .load "r_3" "slot_0",
        .binary "r_4" .xor (.reg "r_2") (.reg "r_3")], .ret (.reg "r_4")⟩]⟩

/-- A diamond carrying its result through a stack slot. -/
def maximum : Function :=
  ⟨"maximum", "ae2a992031017d7633111712351ee5c7", .binary, .aligned,
    [⟨"entry_alloca", [.alloca "slot_0", .alloca "slot_1", .alloca "slot_2",
        .store (.reg "arg_0") "slot_0", .store (.reg "arg_1") "slot_1"], .jump "bb_0"⟩,
      ⟨"bb_0", inputs ++ [.compare "r_2" .ugt (.reg "r_0") (.reg "r_1")],
        .branch "r_2" "bb_2" "bb_3" .plain⟩,
      ⟨"bb_1", [.load "r_5" "slot_1", .store (.reg "r_5") "slot_2"], .jump "bb_4"⟩,
      ⟨"bb_2", [.load "r_3" "slot_0", .store (.reg "r_3") "slot_2"], .jump "bb_4"⟩,
      ⟨"bb_3", [], .jump "bb_1"⟩,
      ⟨"bb_4", [.load "r_4" "slot_2"], .ret (.reg "r_4")⟩]⟩

/-- An assumed slice length, guarded pointer calculation and load. -/
def sliceRead : Function :=
  ⟨"sliceRead", "3c304184eb122a4f2343d54953196d85", .slice, .plain,
    [⟨"entry_alloca", [.alloca "slot_1",
        .compare "slen_0" .ule (.reg "arg_0_len") (.lit 9223372036854775807),
        .assume "slen_0", .store (.reg "arg_1") "slot_1"], .jump "bb_0"⟩,
      ⟨"bb_0", [.load "r_0" "slot_1", .compare "oob_0" .uge (.reg "r_0") (.reg "arg_0_len")],
        .branch "oob_0" "idx_trap_0" "idx_ok_0" .cold⟩,
      ⟨"idx_trap_0", [], .trap (.bounds (.reg "r_0") (.reg "arg_0_len")) 0⟩,
      ⟨"idx_ok_0", [.element "gep_s_1" "arg_0_ptr" (.reg "r_0"), .load "r_1" "gep_s_1"],
        .ret (.reg "r_1")⟩]⟩

/-- All definitions in the order selected by the extractor. -/
def emitted : List Function := [checkedAdd, maximum, quotient, shifted, sliceRead, wrapped]

-- Preserve every byte within the extracted definitions, including newlines.
set_option maxRecDepth 16384 in
theorem exact_text :
    String.join (emitted.map Function.render) = include_str "../bridge/ir/functions.ll" := by
  decide +kernel

end Blood.LLVM.Sample
