import Blood.Compiler.Infer.Bind.Write

/-! Journal safety is independent of the graph and forest invariants
needed to prove that a successful binding solves a type equation. -/
namespace Blood.Compiler.Infer

theorem Arena.resolve_preserves (a : Arena) (nodes : List Ty) (t : TypeId) :
    Preserved a (a.resolve nodes t).2 := Arena.walk_preserves _ _ _ _

namespace Occurs.State
variable {s p : State} {nodes : List Ty} {v : Var} {t : TypeId} {b : Bool}

theorem expand_preserves (s : State) (v : Var) (row : Ty) :
    Arena.Preserved s.arena (s.expand v row).2.arena := by
  unfold expand
  split
  · exact Arena.lookup_preserves _ _
  · exact .refl _

theorem visit_preserves (s : State) (nodes : List Ty) (v : Var) (k : Nat) :
    Arena.Preserved s.arena (s.visit nodes v k).2.arena := by
  unfold visit
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact expand_preserves ⟨s.arena, s.scratch.mark k⟩ v _

theorem step_preserves (s : State) (nodes : List Ty) (v : Var) (t : TypeId) :
    Arena.Preserved s.arena (s.step nodes v t).2.arena :=
  (s.arena.resolve_preserves nodes t).trans
    ((s.resolve nodes t).2.visit_preserves nodes v (s.resolve nodes t).1.index)

theorem scan_preserves {n i : Nat} (ran : scan nodes v n i s = some (b, p)) :
    Arena.Preserved s.arena p.arena := by
  induction n generalizing i s with
  | zero => contradiction
  | succ n ih =>
    rw [scan] at ran
    split at ran
    · cases ran
      exact .refl _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
      obtain ⟨item, _, ran⟩ := ran
      have step := s.step_preserves nodes v item
      cases h : s.step nodes v item with
      | mk action next =>
        rw [h] at step ran
        cases action with
        | found =>
          cases ran
          exact step
        | advance => exact step.trans (ih ran)

/-- Scratch may change freely. The arena is only ever accessed through
the two read operations, even when the search stops early. -/
theorem dispatch_preserves (ran : s.dispatch nodes v t = some (b, p)) :
    Arena.Preserved s.arena p.arena := by
  unfold dispatch at ran
  split at ran
  · cases ran
    exact .refl _
  · split at ran
    · cases ran
      exact Arena.lookup_preserves _ _
    · split at ran
      · cases ran
        exact .refl _
      · exact scan_preserves (s := ⟨s.arena, s.scratch.start nodes.length t⟩) ran

theorem occurs_preserves (ran : s.occurs nodes v t = some (b, p)) :
    Arena.Preserved s.arena p.arena := by
  have lookup := s.arena.lookup_preserves v
  have head := (s.arena.lookup v).2.resolve_preserves nodes t
  unfold occurs at ran
  dsimp only at ran
  exact (lookup.trans head).trans (dispatch_preserves ran)

theorem head_edits {out : Response} (ran : s.bindHead nodes v t = some out) :
    Arena.Edits s.arena out.2.arena 2 := by
  unfold bindHead at ran
  split at ran
  · cases ran
    exact .refl _ _
  · split at ran
    · cases ran
      exact Arena.union_edits _ _ _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
      obtain ⟨⟨found, after⟩, check, rfl⟩ := ran
      have keep := occurs_preserves check
      cases found with
      | true => exact keep.edits.weaken (by decide)
      | false => exact keep.thenEdits ((after.arena.install_edits v t).weaken (by decide))

/-- Two saved rows suffice for every completed execution, regardless of
the returned diagnostic or well-formedness of the input columns. -/
theorem bind_edits {out : Response} (ran : s.bindVar nodes v t = some out) :
    Arena.Edits s.arena out.2.arena 2 := by
  have lookup := s.arena.lookup_preserves v
  have head := (s.arena.lookup v).2.resolve_preserves nodes t
  unfold bindVar at ran
  dsimp only at ran
  exact (lookup.trans head).thenEdits (head_edits ran)

end Occurs.State
end Blood.Compiler.Infer
