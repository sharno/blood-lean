import Blood.Compiler.Infer.Unify.Total
import Blood.Compiler.Infer.Unify.Stable

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Public semantic contract. Both outcomes leave an arena suitable for
the next comparison. Failure may retain scratch work but no changes to
the types, forest or journal. -/
structure Outcome (s : State) (g : Goal) (out : Response) : Prop where
  /-- This covers ranked roots, normalized bindings, acyclicity and stamps. -/
  sound : Sound g.nodes out.2
  /-- Any previous solutions over this body are still valid. -/
  extendsArena : Extends s.arena out.2.arena
  /-- The requested equation holds after commit. -/
  success : out.1 = .ok () → g.holds out.2.arena
  /-- The whole arena, including any outer mark, is restored. -/
  error : ∀ e, out.1 = .error e → out.2.arena = s.arena
  /-- Enough room on entry also suffices for a later transaction. -/
  trail : trailBound out.2.arena ≤ trailBound s.arena

variable {g : Goal} {s : State} {out : Response} {n : Nat}

private theorem close_bound (s : State) :
    trailBound (replace s s.arena.table.close).arena ≤ trailBound s.arena := by
  simp only [trailBound, replace, Table.close]
  split <;> simp

/-- For any two arguments, including absent IDs, a well-formed acyclic
arena has a definite answer within this budget. -/
theorem transaction_total (ok : Sound g.nodes s) (enough : budget g.nodes ≤ n) :
    ∃ response, transaction (solve n) s g = some response ∧ Outcome s g response := by
  unfold transaction
  split
  · next same =>
    exact ⟨_, rfl, ok, .refl _, fun _ => Fits.of_eq (congrArg (norm g.nodes s.arena) same),
      fun _ _ => rfl, Nat.le_refl _⟩
  obtain ⟨result, ran, progress, proved⟩ := sufficient (g := g) (m := .fresh) ok.enter enough
  rw [ran, Option.map_some]
  refine ⟨_, rfl, ?_⟩
  cases answer : result.answer with
  | error err =>
    simp only [settle, answer]
    exact ⟨⟨ok.ready, ok.ranked, progress.stamps, ok.acyclic⟩, .refl _,
      (by intro success; cases success), fun _ _ => rfl, Nat.le_refl _⟩
  | ok u =>
    simp only [settle, answer]
    have kept := progress.toSound.retable (t := result.state.arena.table.close) rfl
    have fits := (proved answer (Certified.fresh _ _ _)).1
    exact ⟨kept, progress.extendsArena,
      fun _ => Fits.later (b := (replace result.state result.state.arena.table.close).arena)
        fits (Extends.refl result.state.arena) progress.ready kept.ready, (by intro e h; cases h),
      Nat.le_trans (close_bound _) progress.trail⟩

/-- The contract also applies to executions that finished with a
smaller budget than the uniform worst case. -/
theorem transaction_correct (ok : Sound g.nodes s)
    (ran : transaction (solve n) s g = some out) : Outcome s g out := by
  let k := max n (budget g.nodes)
  have large : transaction (solve k) s g = some out :=
    Refines.wrapper (stable (Nat.le_max_left ..)) ran
  obtain ⟨_, done, result⟩ := transaction_total (g := g) ok (n := k) (Nat.le_max_right ..)
  rw [large] at done
  cases done
  exact result

/-- A previously established equation survives another complete
transaction in the same body, regardless of its outcome. -/
theorem Outcome.preserves (result : Outcome s g out) (ok : Sound g.nodes s)
    {rel : Types.Rel} {x y : TypeId} (old : Fits g.nodes g.sigs s.arena rel x y) :
    Fits g.nodes g.sigs out.2.arena rel x y :=
  old.later result.extendsArena ok.ready result.sound.ready

end Blood.Compiler.Infer.Unify
