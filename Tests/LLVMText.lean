import Tests.Emitted

namespace Blood.LLVM.Sample

-- Preserve every byte within the extracted definitions, including newlines.
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem exact_text :
    String.join (emitted.map Function.render) = include_str "../bridge/ir/functions.ll" := by
  decide +kernel

end Blood.LLVM.Sample
