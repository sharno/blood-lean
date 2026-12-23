import Tests.BIR.Stores.Cross

namespace Blood.Compiler.BIR.Stores.Tests
open Own
open Own.Vacancies (Instruction OpId)
open Dataflow (Before Certificate)
open Program (Frame)

variable {x : Sample} {c : Certificate Instruction (List Vacancies.Row)}
  {v : Vacancies.Site} {op : OpId} {s : Store} {trace : List Instruction}

/-- Connect the BIR destination back through the mapped CFG store to
an actual take. Logical address equality is conditional on defined reads
at the two sites under the same parameter values. -/
theorem taken_address (mem : x ∈ samples) (dec : x.cfg.decode = some c)
    (corr : Correspond x v op s) (visit : Before c.graph trace (.store v op accepted)) :
    ∃ pre u loan id post, trace = pre ++ .remove u loan id :: post ∧
      (∀ i ∈ post, Numbers.notStore i) ∧ ∀ {args p q l r},
        Numbers.Access (Numbers.Tests.context x.cfg x.defs) args u.place p l →
        Numbers.Access (Numbers.Tests.context x.cfg x.defs) args v.place q r →
        p.root = s.place.original.root ∧
          p.steps.map (Step.denote l) = s.place.original.steps.map (Step.denote r) := by
  obtain ⟨pre, u, loan, id, post, eq, clear, relates⟩ :=
    Numbers.Tests.matching_take (inputs mem) dec visit rfl
  refine ⟨pre, u, loan, id, post, eq, clear, ?_⟩
  intro args p q l r left right
  obtain ⟨row, hit, rfl⟩ := right.bound
  change x.cfg.paths.bindings[v.place]? = some row at hit
  have addr := corr.address
  rw [hit, Option.map_some] at addr
  rw [← Option.some.inj addr]
  exact relates left right

/-- A nested field after an index supplies the type. The lane before the
field carries a different classification and a proved bounds check. -/
private def nested : Store := ⟨3, 5, ⟨0, [.index 14 0 .proved, .field 8 1]⟩, 16, .replace⟩

example : store [0] [0, 1] nested = some (.failed ⟨3, 5, .fillOccupied⟩) := by
  rw [store_eq]
  decide +kernel

example : store [0] [1, 0] nested = some .passed := by rw [store_eq]; decide +kernel

example : store [0] [1] nested = some .passed := by rw [store_eq]; decide +kernel

example : store [0] [0, 2] nested = some (.failed ⟨3, 5, .dimensions⟩) := by
  rw [store_eq]
  decide +kernel

/-- Invalid root takes precedence over a linear final hop. -/
example : store [] [0, 1] nested = some (.failed ⟨3, 5, .dimensions⟩) := by
  rw [store_eq]
  decide +kernel

/-- An unresolved tag lookup has no result. It cannot stand for a rejection. -/
example : check ⟨[], 0, 1, 0, [], 0, .store nested.place, [0, 1]⟩ = none := by
  rw [check_eq]
  decide +kernel

example : check ⟨[], 0, 1, 0, [.other, .projected], 1, .other, [0, 1]⟩ = some .passed := by
  rw [check_eq]
  decide +kernel

example : check ⟨[], 0, 1, 0, [.whole, .projected], 0, .store nested.place, []⟩ = some .passed := by
  rw [check_eq]
  decide +kernel

/-- A mismatched lowering can preserve the diagnostic and still fail the
address and source-register comparison. -/
private def altered (reg src : UInt32) : Sample :=
  ⟨Vacancies.Fixtures.swap, Vacancies.Fixtures.swapInputs,
    { Fixtures.swap with stores := [⟨1, 2, ⟨0, [.index reg 1 .checked]⟩, src, .plain⟩] }⟩

example : (altered 4 6).check = false ∧ (altered 5 7).check = false ∧
    (altered 5 6).check = true := by decide +kernel

end Blood.Compiler.BIR.Stores.Tests
