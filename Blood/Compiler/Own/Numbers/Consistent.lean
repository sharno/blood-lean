import Blood.Compiler.Own.Numbers.Definitions
import Blood.Compiler.Own.Vacancies.Denote

namespace Blood.Compiler.Own.Numbers
open Vacancies (ValueId Consistent)

/-- A partial interpretation by value id. The first occurrence can propose
a formula, but each use must independently prove it has that same formula. -/
abbrev Meanings := List (ValueId × Formula)

/-- Both tables are verified. Their construction need not be trusted. -/
structure Certificate where
  /-- Expressions for registers. -/
  regs : Symbols
  /-- Expressions for value names. -/
  ids : Meanings

/-- The environment actually used to evaluate a place, at a particular instant. -/
def Reads (s : Registers) (read : Indices) (steps : List (Step Nat)) : Prop :=
  ∀ i, Step.index i ∈ steps → s (.temp i) = some (read i : Int)

namespace Certificate

variable (c : Certificate)

/-- A name appearing at an index must have a known origin. -/
def index (names : List ValueId) (i : Nat) : Bool :=
  match names[i]?, c.regs.lookup (.temp i) with
  | some v, some x => c.ids.lookup v == some x
  | _, _ => false

/-- Check every index on every binding, not just the chosen stores. -/
def accepts (g : Context) (names : List ValueId) : Bool :=
  g.definitions.all (Write.accepts c.regs) &&
    g.places.all fun b => b.place.steps.all fun
      | .index i => c.index names i
      | .field _ | .payload .. | .deref | .unionField _ => true

/-- Only the values of observed indices matter. Any assignment on unused
names yields the same theorem. -/
def values (args : Inputs) (unused : ValueId → Nat) (id : ValueId) : Nat :=
  match c.ids.lookup id with
  | none => unused id
  | some x => (x.eval args).toNat

variable {c} {g : Context} {names : List ValueId} {b : Binding} {i : Nat} {v : ValueId}

theorem known (ok : c.accepts g names = true) (mem : b ∈ g.places)
    (step : Step.index i ∈ b.place.steps) :
    ∃ name x, names[i]? = some name ∧ c.regs.lookup (.temp i) = some x ∧
      c.ids.lookup name = some x := by
  have seen : c.index names i = true := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ mem) _ step
  unfold index at seen
  cases left : names[i]? <;> cases right : c.regs.lookup (.temp i) <;>
    simp_all

/-- No equality assumption between uses of one name. The origin checks
and independent concrete executions imply it, even at separate sites. -/
theorem consistent (ok : c.accepts g names = true) (mem : b ∈ g.places)
    {args : Inputs} {s : Registers} {read : Indices}
    (run : Write.Reachable g.definitions args s) (defined : Reads s read b.place.steps)
    (unused : ValueId → Nat) : Consistent names (c.values args unused) read b.place.steps := by
  intro j id hj hv
  obtain ⟨name, x, hname, reg, tag⟩ := known ok mem hj
  rw [hv] at hname
  cases hname
  have eq := Write.invariant (Bool.and_eq_true_iff.mp ok).1 run (.temp j) x _ reg (defined j hj)
  simp [values, tag, eq]

end Certificate

namespace Context

/-- Infer candidate expressions from flat definitions. A missing candidate
cannot justify an index. -/
def infer (g : Context) (names : List ValueId) : Certificate :=
  let syms := Write.infer g.definitions
  let ids := names.zipIdx.filterMap fun (name, i) =>
    (syms.lookup (.temp i)).map fun e => (name, e)
  ⟨syms, ids⟩

/-- The producer and independently checked certificate. -/
def validated (g : Context) (names : List ValueId) : Bool := (g.infer names).accepts g names

end Context
end Blood.Compiler.Own.Numbers
