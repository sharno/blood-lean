import Tests.Types.Children
import Tests.Types.Linked
import Tests.Types.Casts
import Blood.Compiler.Types.Append
import Blood.Surface.Locations

namespace Blood.Compiler.Types.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Independently locate all declarations in the two excerpts. -/
theorem library :
    Surface.locations rawstep = some
      [⟨"ty_absent", 2, 2⟩, ⟨"ty_kid", 7, 17⟩, ⟨"ty_binders_same", 20, 24⟩,
       ⟨"ty_leaf", 28, 30⟩, ⟨"ty_step", 41, 67⟩] ∧
    Surface.locations rawchildren = some
      [⟨"lossless_int_cast_tys", 4, 13⟩, ⟨"ty_child_at", 17, 29⟩,
       ⟨"ty_children", 32, 38⟩, ⟨"ty_with_children", 42, 56⟩, ⟨"ty_stored", 61, 67⟩] := by
  decide +kernel

variable {δ : Type} {a : Arena δ} {before : List Ty} {x y : Nat}

/-- Run the parsed child routines on the entire source arena. -/
def copyAfter (before : List Ty) (a : Arena δ) : Option (Arena δ) := do
  let copied ← a.nodes.mapM (rename (before.length + ·))
  return ⟨before ++ copied, a.name⟩

theorem copy_exact (a : Arena δ) (before : List Ty) :
    copyAfter before a = some (a.relocate before) := by
  have eq : rename (before.length + ·) =
      (fun t => (pure (t.remap (before.length + ·)) : Option Ty)) :=
    funext (rename_exact _)
  rw [copyAfter, eq, List.mapM_pure]
  rfl

/-- After rebuilding every row at fresh offsets, compare using the
interpreted step, child and binder helpers. Includes cyclic signatures. -/
theorem copy_decision [DecidableEq δ] (valid : Closed a.nodes) (initial : Closed before)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    (do
      let b ← copyAfter before a
      decoder.check b .queue (before.length + x) (before.length + y)) =
      decoder.check a .stack x y := by
  rw [copy_exact]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Program.Decoder.check_exact decoder_exact, Program.Decoder.check_exact decoder_exact,
    (Arena.relocate_copy valid before).check valid (Arena.relocate_closed valid initial)
      left right .stack .queue 16 16]

end Blood.Compiler.Types.Tests
