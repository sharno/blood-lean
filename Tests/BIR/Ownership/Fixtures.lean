import Tests.BIR.Ownership.RecordGraphs
import Tests.BIR.Ownership.PackageGraphs

namespace Blood.Compiler.BIR.Ownership.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Checked ownership graphs generated at the pinned revision. -/
private def strings : Rows :=
  [("identity", ⟨[.unit, .text, .view 1], [], [.view], [2], [2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 0, []⟩, .value, .copy⟩], .ret 0⟩],
       [[⟨0, []⟩]], [[]], [[⟨[], .view, [.held 0 []]⟩]], []⟩),
   ("passStr", ⟨[.unit, .text], [], [.move], [1], [1], 1, 0,
       [⟨[.read 0 ⟨⟨.local 0, []⟩, .move, .take⟩], .ret 0⟩],
       [[⟨0, []⟩]], [[]], [[]], []⟩),
   ("expose", ⟨[.unit, .text, .view 1, .int false 64], [], [.view], [1], [3, 1, 3, 1, 2], 2, 0,
       [⟨[.pure 0 (.bits 0) [] .checked,
          .read 1 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 2 .len [.temp 1],
          .read 3 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 4 .slice [.temp 3, .temp 0, .temp 2]], .ret 4⟩],
       [[⟨0, []⟩]], [[]], [[⟨[], .view, [.storage 0 []]⟩]], []⟩),
   ("exclusive", ⟨[.unit, .text, .view 1, .int false 64], [], [.mut], [1], [3, 1, 3, 1, 2], 2, 0,
       [⟨[.pure 0 (.bits 0) [] .checked,
          .read 1 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 2 .len [.temp 1],
          .read 3 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 4 .slice [.temp 3, .temp 0, .temp 2]], .ret 4⟩],
       [[⟨0, []⟩]], [[]], [[⟨[], .mut, [.storage 0 []]⟩]], []⟩),
   ("whichever", ⟨[.unit, .text, .view 1, .bool], [], [.view, .view, .view], [2, 2, 3], [3, 2, 2, 2, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 2, []⟩, .value, .copy⟩], .branch 0 2 3⟩,
        ⟨[.read 3 ⟨⟨.local 1, []⟩, .value, .copy⟩,
          .fill ⟨.temp 4, []⟩ 3], .jump 4⟩,
        ⟨[.read 1 ⟨⟨.local 0, []⟩, .value, .copy⟩,
          .fill ⟨.temp 4, []⟩ 1], .jump 4⟩, ⟨[], .jump 1⟩,
        ⟨[.read 2 ⟨⟨.temp 4, []⟩, .move, .take⟩], .ret 2⟩],
       [[⟨0, []⟩], [⟨1, []⟩], [⟨2, []⟩]], [[], [], []], [[⟨[], .view, [.held 0 [], .held 1 []]⟩]], []⟩),
   ("branchView", ⟨[.unit, .text, .bool, .view 1, .int false 64], [], [.view, .view, .view], [1, 1, 2], [2, 4, 1, 4, 1, 3, 4, 1, 4, 1, 3, 3, 3], 3, 0,
       [⟨[.read 0 ⟨⟨.local 2, []⟩, .value, .copy⟩], .branch 0 2 3⟩,
        ⟨[.pure 6 (.bits 0) [] .checked,
          .read 7 ⟨⟨.local 1, []⟩, .value, .read⟩,
          .intrinsic 8 .len [.temp 7],
          .read 9 ⟨⟨.local 1, []⟩, .value, .read⟩,
          .intrinsic 10 .slice [.temp 9, .temp 6, .temp 8],
          .fill ⟨.temp 12, []⟩ 10], .jump 4⟩,
        ⟨[.pure 1 (.bits 0) [] .checked,
          .read 2 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 3 .len [.temp 2],
          .read 4 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 5 .slice [.temp 4, .temp 1, .temp 3],
          .fill ⟨.temp 12, []⟩ 5], .jump 4⟩, ⟨[], .jump 1⟩,
        ⟨[.read 11 ⟨⟨.temp 12, []⟩, .move, .take⟩], .ret 11⟩],
       [[⟨0, []⟩], [⟨1, []⟩], [⟨2, []⟩]], [[], [], []], [[⟨[], .view, [.storage 0 [], .storage 1 []]⟩]], []⟩),
   ("sliceLoan", ⟨[.unit, .text, .view 1, .slice 2, .int false 64], [⟨3, .index 0, 2⟩], [.view, .view], [3, 4], [4, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 1, []⟩, .value, .copy⟩,
          .read 1 ⟨⟨.local 0, [.index 0]⟩, .value, .copy⟩], .ret 1⟩],
       [[⟨0, [.element]⟩], [⟨1, []⟩]], [[], []], [[⟨[], .view, [.held 0 [.element]]⟩]], []⟩),
   ("strSwap", ⟨[.unit, .text], [], [.mut, .move], [1, 1, 1], [1, 1, 0, 1], 1, 0,
       [⟨[.read 0 ⟨⟨.local 0, []⟩, .move, .take⟩,
          .fill ⟨.local 2, []⟩ 0,
          .read 1 ⟨⟨.local 1, []⟩, .move, .take⟩,
          .fill ⟨.local 0, []⟩ 1,
          .pure 2 (.bits 0) [] .checked,
          .read 3 ⟨⟨.local 2, []⟩, .move, .take⟩,
          .scopeEnd [2]], .ret 3⟩],
       [[⟨0, []⟩], [⟨1, []⟩]], [[⟨0, []⟩], []], [[]], []⟩),
   ("strSwapWhen", ⟨[.unit, .text, .bool], [], [.mut, .move, .view], [1, 1, 2, 1], [2, 1, 1, 0, 1, 1, 1, 1], 1, 0,
       [⟨[.read 0 ⟨⟨.local 2, []⟩, .value, .copy⟩], .branch 0 2 3⟩,
        ⟨[.read 6 ⟨⟨.local 1, []⟩, .move, .take⟩,
          .fill ⟨.temp 7, []⟩ 6], .jump 4⟩,
        ⟨[.read 1 ⟨⟨.local 0, []⟩, .move, .take⟩,
          .fill ⟨.local 3, []⟩ 1,
          .read 2 ⟨⟨.local 1, []⟩, .move, .take⟩,
          .fill ⟨.local 0, []⟩ 2,
          .pure 3 (.bits 0) [] .checked,
          .read 4 ⟨⟨.local 3, []⟩, .move, .take⟩,
          .scopeEnd [3],
          .fill ⟨.temp 7, []⟩ 4], .jump 4⟩, ⟨[], .jump 1⟩,
        ⟨[.read 5 ⟨⟨.temp 7, []⟩, .move, .take⟩], .ret 5⟩],
       [[⟨0, []⟩], [⟨1, []⟩], [⟨2, []⟩]], [[⟨0, []⟩], [], []], [[]], []⟩),
   ("editAndLend", ⟨[.unit, .text, .view 1, .int false 64], [], [.mut, .move], [1, 1], [1, 0, 3, 1, 3, 1, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 1, []⟩, .move, .take⟩,
          .fill ⟨.local 0, []⟩ 0,
          .pure 1 (.bits 0) [] .checked,
          .pure 2 (.bits 0) [] .checked,
          .read 3 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 4 .len [.temp 3],
          .read 5 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 6 .slice [.temp 5, .temp 2, .temp 4]], .ret 6⟩],
       [[⟨0, []⟩], [⟨1, []⟩]], [[⟨0, []⟩], []], [[⟨[], .view, [.storage 0 []]⟩]], []⟩),
   ("borrowAndWrite", ⟨[.unit, .text, .view 1, .int false 64], [], [.view, .mut, .move], [1, 1, 1, 2], [3, 1, 3, 1, 2, 1, 0, 2], 2, 0,
       [⟨[.pure 0 (.bits 0) [] .checked,
          .read 1 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 2 .len [.temp 1],
          .read 3 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 4 .slice [.temp 3, .temp 0, .temp 2],
          .fill ⟨.local 3, []⟩ 4,
          .read 5 ⟨⟨.local 2, []⟩, .move, .take⟩,
          .fill ⟨.local 1, []⟩ 5,
          .pure 6 (.bits 0) [] .checked,
          .read 7 ⟨⟨.local 3, []⟩, .value, .copy⟩,
          .scopeEnd [3]], .ret 7⟩],
       [[⟨0, []⟩], [⟨1, []⟩], [⟨2, []⟩]], [[], [⟨1, []⟩], []], [[⟨[], .view, [.storage 0 []]⟩]], []⟩),
   ("discard", ⟨[.unit, .text, .int false 64], [], [.move], [1], [1, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 1 .len [.temp 0]], .ret 1⟩],
       [[⟨0, []⟩]], [[]], [[]], []⟩),
   ("reorder", ⟨[.unit, .text, .view 1, .int false 64], [], [.mut, .mut], [1, 1, 1], [1, 1, 0, 1, 0, 3, 1, 3, 1, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 0, []⟩, .move, .take⟩,
          .fill ⟨.local 2, []⟩ 0,
          .read 1 ⟨⟨.local 1, []⟩, .move, .take⟩,
          .fill ⟨.local 0, []⟩ 1,
          .pure 2 (.bits 0) [] .checked,
          .read 3 ⟨⟨.local 2, []⟩, .move, .take⟩,
          .fill ⟨.local 1, []⟩ 3,
          .pure 4 (.bits 0) [] .checked,
          .pure 5 (.bits 0) [] .checked,
          .read 6 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 7 .len [.temp 6],
          .read 8 ⟨⟨.local 0, []⟩, .value, .read⟩,
          .intrinsic 9 .slice [.temp 8, .temp 5, .temp 7],
          .scopeEnd [2]], .ret 9⟩],
       [[⟨0, []⟩], [⟨1, []⟩]], [[⟨0, []⟩], [⟨1, []⟩]], [[⟨[], .view, [.storage 0 []]⟩]], []⟩),
   ("twoElements", ⟨[.unit, .text, .view 1, .slice 2, .int false 64, .bool], [⟨3, .index 1, 2⟩, ⟨3, .index 4, 2⟩], [.view, .view, .view, .view], [3, 4, 4, 5], [5, 4, 2, 2, 4, 2, 2], 2, 0,
       [⟨[.read 0 ⟨⟨.local 3, []⟩, .value, .copy⟩], .branch 0 2 3⟩,
        ⟨[.read 4 ⟨⟨.local 2, []⟩, .value, .copy⟩,
          .read 5 ⟨⟨.local 0, [.index 4]⟩, .value, .copy⟩,
          .fill ⟨.temp 6, []⟩ 5], .jump 4⟩,
        ⟨[.read 1 ⟨⟨.local 1, []⟩, .value, .copy⟩,
          .read 2 ⟨⟨.local 0, [.index 1]⟩, .value, .copy⟩,
          .fill ⟨.temp 6, []⟩ 2], .jump 4⟩, ⟨[], .jump 1⟩,
        ⟨[.read 3 ⟨⟨.temp 6, []⟩, .move, .take⟩], .ret 3⟩],
       [[⟨0, [.element]⟩], [⟨1, []⟩], [⟨2, []⟩], [⟨3, []⟩]], [[], [], [], []], [[⟨[], .view, [.held 0 [.element]]⟩]], []⟩)]

/-- Strings followed by closed record declarations. -/
def original : Rows := strings ++ recordGraphs ++ packageGraphs

/-- The later compiler reports the shared permission of the returned
view even when the storage was lent mutably. All other rows agree. -/
def current : Rows := original.map fun (name, g) =>
  (name, {g with origins := g.origins.map fun row => row.map fun o => {o with kind := .view}})

/-- Complete library modules produced by the pinned compiler. -/
def input := include_str "Views.hex"

/-- Complete library modules produced at 31507c83. -/
def input31 := include_str "Views31.hex"

theorem change : original ≠ current ∧ original.map Prod.fst = current.map Prod.fst := by
  decide +kernel

theorem pinned : Certified original input := certified (by decide +kernel)

theorem v31 : Certified current input31 := certified (by decide +kernel)

end Blood.Compiler.BIR.Ownership.Tests
