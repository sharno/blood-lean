import Tests.Kernel.All

namespace Blood.Prove.Numeric.Kernel
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Additional span declarations with all their callees available. -/
def spanSources := directSites.map (fun s => excerpt kernel s.first s.last)

theorem extend_build {texts : List String} {lib : Library} (ok : build texts = some lib)
    (tail : List String) : build (texts ++ tail) = tail.foldlM link lib := by
  unfold build at *
  rw [List.foldlM_append, ok]
  rfl

/-- Check the extra declarations in a library built entirely from source.
This establishes typing and complete matches, independently of whether
the integer arithmetic has enough space on a particular input. -/
theorem span_linked :
    (build (Tests.sources ++ spanSources)).map (fun fs => fs.reverse.map (·.header.name)) =
      some ((sites ++ directSites).map (·.name)) := by
  rw [extend_build exact_library]
  decide +kernel

private def run (arms : String) (x : Stamped.Span) : Option (Option UInt64) := do
  let code ← read [] ⟨"f", [("x", .tagged)], .uint⟩
    ("pub fn f(x: Span) -> u64 { match x { " ++ arms ++ " } }")
  return code (x, ())

private def guarded :=
  "Span.Unsigned { bits: _, lo, hi } if lo != 0 => hi / lo, " ++
  "Span.Unsigned { bits: _, lo: _, hi } => hi, _ => 1"

example : run guarded (.unsigned 8 2 12) = some (some 6) := by decide +kernel
example : run guarded (.unsigned 8 0 12) = some (some 12) := by decide +kernel
example : run guarded (.signed 8 2 12) = some (some 1) := by decide +kernel

-- Failure of a selected guard cannot turn into a fallback value.
example : run "Span.Unsigned { bits, lo, hi } if hi / lo > 0 => 2, _ => 3"
    (.unsigned 8 0 12) = some none := by decide +kernel

example : run "Span.Unsigned | Span.Signed => 7" (.signed 8 2 4) =
    some (some 7) := by decide +kernel

example : run "Span.Float32 => 7, _ => 1" (.unsigned 8 2 4) = none := by decide +kernel

-- The last arm is conditional, so these patterns do not cover the domain.
example : run "Span.Unsigned { bits, .. } => 1, _ if true => 2" (.unsigned 8 2 12) =
    none := by decide +kernel

-- No mis-typed body, duplicate name or missing field can yield code.
example : run "Span.Signed { bits, lo, hi } => lo, _ => 0" (.unsigned 8 2 12) =
    none := by decide +kernel

example : run "Span.Unsigned { bits, lo: v, hi: v } => v, _ => 0" (.unsigned 8 2 12) =
    none := by decide +kernel

example : run "Span.Unsigned { bits, lo } => lo, _ => 0" (.unsigned 8 2 12) =
    none := by decide +kernel

end Blood.Prove.Numeric.Kernel
