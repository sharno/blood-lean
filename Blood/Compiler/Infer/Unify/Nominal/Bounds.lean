import Blood.Compiler.Infer.Unify.Nominal.Program

namespace Blood.Compiler.Infer.Unify.Nominal
open Prove.Source (Ref)
open Prove.Source.Typed (Block)
open Prove.Source.Typed.Control

theorem count_eq (lib : Library) (s : Table) :
    sigCount.body.run (meaning lib) (s, ()) = some s.count := by
  simp [sigCount, Block.run, Nominal.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
    meaning, Table.count]
  split <;> rfl

theorem suppressed_eq (lib : Library) (s : Table) (r j : Nat) :
    suppressed.eval (meaning lib) (r, s, r, j, ()) = some (s.hidden r j) := by
  simp [suppressed, Nominal.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
    meaning, Table.hidden]
  by_cases aligned : s.lengths.length = s.edges.length
  · by_cases inside : r < s.lengths.length <;> simp [← aligned, inside]
  · simp [aligned]

theorem hop_eq (lib : Library) (s : Table) (r j : Nat) :
    sigHop.body.run (meaning lib) (s, r, j, ()) = some (s.hop r j) := by
  simp [sigHop, Block.run, Nominal.read, Prove.Source.resolve, Ref.get,
    Prove.Source.Typed.Term.eval, meaning, Option.bind_assoc, Table.hop]
  erw [suppressed_eq lib s r j, Option.bind_some]
  by_cases hide : s.hidden r j = true
  · simp [hide, Prove.Source.Typed.Context.leave]
  · by_cases outside : s.edges.length ≤ r
    · simp [hide, outside]
    · have row := List.getElem?_eq_getElem (Nat.lt_of_not_ge outside) (l := s.edges)
      by_cases absent : s.edges[r].length ≤ j
      · simp [hide, outside, row, absent]
      · simp [hide, outside, row, absent, List.getElem?_eq_getElem (Nat.lt_of_not_ge absent)]

theorem lookup_eq (s : Table) (p : Types.Path) :
    lookup.body.run (meaning imports) (s, p, ()) = some (s.lookup p) := by
  obtain ⟨slots, f⟩ := p
  cases f
  · cases slots with
    | nil => rfl
    | cons i is =>
      simp [lookup, Block.run, Nominal.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
        meaning, Option.bind_assoc,
        Prove.Source.Typed.Actuals.eval, call, imports, Table.walk, Table.lookup]
      by_cases outside : s.slot.length ≤ i
      · simp [outside]
      · simp [outside, List.getElem?_eq_getElem (Nat.lt_of_not_ge outside)]
  · rfl

end Blood.Compiler.Infer.Unify.Nominal
