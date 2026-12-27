import Tests.Infer.Unify.Transaction
import Blood.Compiler.Infer.Unify.Sequence

namespace Blood.Compiler.Infer.Tests.Checked
open Unify
open Occurs (State)

/-- The depth is chosen from the supplied body, independently of the
number of equations that have already been submitted. -/
def call (s : State) (g : Goal) : Option Response := execute (budget g.nodes) s g

theorem available : Executes call := by
  intro g s input
  obtain ⟨out, ran, _⟩ := total (g := g) input.toSound input.limits input.clean input.mark
    (Nat.le_refl _)
  refine ⟨out, ran, input.result (n := budget g.nodes) ?_⟩
  rw [execute_eq input.toSound input.limits input.clean input.mark] at ran
  exact ran

variable {s : State} {nodes : List Ty}

/-- Execute arbitrary equations using the parsed signature walk. -/
theorem many (input : Input nodes s) (sigs : Nominal.Table) (es : List Equation) :
    ∃ reports post, Unify.sequence call nodes (Signatures.checked sigs) es s = some (reports, post) ∧
      Results nodes sigs.lookup s es reports post := by
  rw [Signatures.checked_eq]
  exact available.sequence_total input _ es

/-- Caller-owned checkpoint. The recovery budget is determined before
the first call, regardless of how many of the requests might write. -/
def speculate (nodes : List Ty) (sigs : Signatures) (es : List Equation) (s : State) :
    Option (List Report × State × State) := do
  let (saved, table) ← mark s.arena.table
  let (reports, post) ← Unify.sequence call nodes sigs es (replace s table)
  let restored ← rollback post.arena.table saved (2 * s.arena.table.rows.slots.countP unassigned)
  return (reports, post, replace post restored)

/-- The results all hold in the speculative state. Rolling back once
then restores every arena field and leaves valid scratch for later use. -/
theorem speculate_total (input : Input nodes s) (room : s.arena.table.marks.length + 2 < 2^64)
    (sigs : Signatures) (es : List Equation) :
    ∃ reports post, speculate nodes sigs es s = some (reports, post, ⟨s.arena, post.scratch⟩) ∧
      Results nodes sigs (enter s) es reports post ∧ Input nodes ⟨s.arena, post.scratch⟩ := by
  have inside : Input nodes (enter s) :=
    ⟨input.toSound.enter.toSound, input.limits.enter, Table.clean_begin _, room⟩
  obtain ⟨reports, post, ran, proof⟩ := available.sequence_total inside sigs es
  have cost : post.arena.table.undo.length - s.arena.table.mark.trail ≤
      2 * s.arena.table.rows.slots.countP unassigned :=
    Nat.sub_le_iff_le_add'.mpr proof.edits.budget
  have recovered : post.arena.table.rollback s.arena.table.mark = some s.arena.table :=
    proof.edits.changes.rollback input.clean
  have names : post.arena.tys = s.arena.tys := proof.edits.tys
  have origins : post.arena.origins = s.arena.origins := proof.edits.origins
  refine ⟨reports, post, ?_, proof, ⟨⟨input.ready, input.ranked, proof.input.stamps, input.acyclic⟩,
    input.limits, input.clean, input.mark⟩⟩
  rw [speculate, mark_eq _ input.mark]
  simp only [Option.bind_eq_bind, Option.bind_some]
  erw [ran]
  simp [rollback_eq _ _ _ cost, recovered, replace, names, origins]

end Blood.Compiler.Infer.Tests.Checked
