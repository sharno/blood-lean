import Tests.Signature.Incremental

namespace Blood.Compiler.Signature.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

private theorem query_widths : graphs.all (fun b =>
    (b.reads ++ b.changes).all fun ps => ps.all fun p => decide (p.steps.length < 2^64)) =
    true := by decide +kernel

variable {b : Body} {k : Effect} {row stream : List ParamPath}

theorem row_sized (mem : b ∈ graphs) (entry : row ∈ b.table k) : Sized row := by
  have rows := List.all_eq_true.mp query_widths b mem
  intro p h
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp rows row (by
    cases k
    · exact List.mem_append_left _ entry
    · exact List.mem_append_right _ entry)) p h)

/-- Independent of order and duplicate count, the source-checked
incremental procedures reconstruct each exported read and change row. -/
theorem reproduce_row (mem : b ∈ graphs) (entry : row ∈ b.table k)
    (width : stream.length < 2^64) (members : ∀ p, p ∈ stream ↔ p ∈ row) :
    insertAll (mode k) [] stream = some row ∧ compactPaths (mode k) row = some row := by
  have size := Lookup.row_bound mem entry
  have fits : Sized stream := fun p h => row_sized mem entry p ((members p).mp h)
  have can := (summaries mem k).1 row entry
  have spec := Compact.normalize_ok (mode k) row
  have stable := spec.canonical.unique can (fun p => spec.represents.iff_includes p)
  rw [batch_incremental (mode k) width size fits members,
    compact_paths_eq Vector.replay_sorts _ size, stable]
  exact ⟨rfl, rfl⟩

/-- The source operations preserve the caller's view decision under
arbitrary argument substitution. -/
theorem kept_views (m : Mode) (width : stream.length < 2^64) (fits : Sized stream)
    (args : Arguments) (view : Path) :
    ∃ out, insertAll m [] stream = some out ∧ compactPaths m stream = some out ∧
      avoids view (rebase args out) = avoids view (rebase args stream) := by
  rw [batch_incremental m width width fits (fun _ => Iff.rfl),
    compact_paths_eq Vector.replay_sorts _ width]
  exact ⟨_, rfl, rfl, (Compact.normalize_ok m stream).represents.exact_views _ _⟩

/-- A checked incremental write summary suffices for the ownership
machine's unchanged-view theorem on all finite direct write traces. -/
theorem inserted_safe {args : Arguments} {view : Path} {out trace : List Path}
    {before after : Value} (valid : b.checkEffects = true)
    (width : b.changes.flatten.length < 2^64) (fits : Sized b.changes.flatten)
    (ran : (insertAll .through [] b.changes.flatten).map (rebase args) = some out)
    (safe : avoids view out = true) (changes : Changes b args trace)
    (writes : ApplyWrites before trace after) : after.read view = before.read view := by
  obtain ⟨paths, result, _, same⟩ := kept_views .through width fits args view
  rw [result, Option.map_some, Option.some.injEq] at ran
  subst out
  exact exported_view_preserved valid (same.symm.trans safe) changes writes

end Blood.Compiler.Signature.Tests
