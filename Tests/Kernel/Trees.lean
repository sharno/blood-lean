import Tests.SurfaceCache

namespace Blood.Surface.Tests

private abbrev Key := Nat × Nat

private def ranges (rows : List Site) := rows.map (fun s => (s.first, s.last))

private def keys := ranges sites ++ ranges payloadSites

open Lean Elab Term in
/-- Propose the numeric source trees for independent kernel checking. -/
elab "numericTrees%" : term => quoteTrees readSite (sites ++ payloadSites)

private def proposed : Parsed := numericTrees%

/-- The proposed tree for a line range. -/
def cached (first last : Nat) := proposed.lookup (first, last)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Every cached numeric declaration parses from its original lines. -/
theorem all_read : keys.all (parses kernel proposed) = true := by
  rw [keys, List.all_append, Bool.and_eq_true_iff]
  constructor <;> decide +kernel

theorem read_range (first last : Nat) (known : (first, last) ∈ keys) :
    parse (excerpt kernel first last) = cached first last := parsed_at all_read known

end Blood.Surface.Tests

namespace Blood.Prove.Numeric.Kernel

/-- Preserve the closed elaboration as a single term while specializing
its body to one case of a finite input type. -/
theorem function_eq {α β : Type} {f : Option (α → β)} {g : α → β} (ok : f.isSome)
    (eq : ∀ args, f.get ok args = g args) : f = some g := by
  rw [← funext eq]
  exact (Option.some_get ok).symm

end Blood.Prove.Numeric.Kernel
