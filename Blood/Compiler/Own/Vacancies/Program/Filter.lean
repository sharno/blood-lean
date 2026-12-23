import Blood.Compiler.Own.Vacancies.Program.Helpers

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- The two semantic keys supplied to the loops. -/
structure Comparisons (lib : Imports) : Prop where
  /-- All four identity fields. -/
  same : ∀ a b, lib.same a b = some (a.key == b.key)
  /-- Only the path and index identity vector. -/
  slot : ∀ a p vs, lib.slot a p vs = some (a.key.slot == ⟨p, vs⟩)

variable {lib : Imports}

/-- Flow skips slot equality if there are no element projections. -/
def matchesRow (s : Slot) (v : Row) : Bool :=
  decide (s.indices.length > 0) && v.key.slot == s

/-- Mapped observations of the original vector. -/
def anyHit (xs : List Row) (s : Slot) : Bool := xs.any (fun v => matchesRow s v)

/-- A single maybe invalidates the result even if other rows are definite. -/
def anyMaybe (xs : List Row) (s : Slot) : Bool :=
  xs.any fun v => matchesRow s v && v.maybe

/-- Keep all other entries in their original order. -/
def retained (xs : List Row) (s : Slot) : List Row := xs.filter (!matchesRow s ·)

theorem refill_result (xs : List Row) (s : Slot) :
    Vacancies.refill xs s = (anyHit xs s && !anyMaybe xs s, retained xs s) := by
  obtain ⟨path, indices⟩ := s
  cases indices <;> simp [Vacancies.refill, anyHit, anyMaybe, matchesRow, retained,
    definite, present, uncertain, bne]
  exact (List.filter_eq_self.mpr (by simp)).symm

/-- Drop the per-iteration variable, preserving the three accumulators. -/
def refillLoop (lib : Imports) (v : Row) (env : Environment Value keepArgs) :=
  unbind (refillStep.run (runtime lib) 0 (v, env))

theorem refill_step (ok : Comparisons lib) (s : Slot) (v : Row)
    (tail : Environment Value refillArgs) (ys : List Row) (sure closed : Bool)
    (fits : ys.length + 1 < 2^64) :
    refillLoop lib v (ys, sure, closed, s.path, s.indices, tail) =
      some (.normal,
        (if matchesRow s v then ys else ys ++ [v]),
        (sure && !(matchesRow s v && v.maybe)), (closed || matchesRow s v),
        s.path, s.indices, tail) := by
  simp [refillLoop, refillStep, Stmt.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, Ref.set, runtime,
    meaning, unary, binary, literal, act, invoke, ok.slot, appendOne, fits, matchesRow,
    unbind, thenDo]
  rw [show Slot.mk s.path s.indices = s from rfl]
  by_cases indexed : 0 < s.indices.length <;> cases eq : (v.key.slot == s) <;>
    cases v.maybe <;> simp [indexed] <;> grind

theorem refill_loop (ok : Comparisons lib) (s : Slot) (xs : List Row)
    (tail : Environment Value refillArgs) (ys : List Row) (sure closed : Bool)
    (fits : ys.length + xs.length < 2^64) :
    forList (refillLoop lib) xs (ys, sure, closed, s.path, s.indices, tail) =
      some (.normal, ys ++ retained xs s, (sure && !anyMaybe xs s), (closed || anyHit xs s),
        s.path, s.indices, tail) := by
  induction xs generalizing ys sure closed with
  | nil => simp [forList, retained, anyMaybe, anyHit]
  | cons v vs ih =>
    rw [List.length_cons] at fits
    have next : (if matchesRow s v then ys else ys ++ [v]).length + vs.length < 2^64 := by
      split <;> simp <;> omega
    rw [forList, refill_step ok s v tail ys sure closed (by omega)]
    simp only [resume, Option.bind_eq_bind, Option.bind_some]
    rw [ih _ _ _ next]
    cases h : matchesRow s v <;>
      simp [anyMaybe, anyHit, retained, h, Bool.and_assoc]

theorem run_end (ok : Comparisons lib) (s : Slot) (xs : List Row)
    (g : List Binding) (d : List Id) (m : List ValueId) (p : Nat)
    (fits : xs.length < 2^64) :
    refillEnd.run (runtime lib) 0 ([], true, false, s.path, s.indices, g, d, m, xs, p, ()) =
      some (.returned (Vacancies.refill xs s).1, retained xs s, !anyMaybe xs s, anyHit xs s,
        s.path, s.indices, g, d, m, (Vacancies.refill xs s).2, p, ()) := by
  have loop := refill_loop ok s xs (g, d, m, xs, p, ()) [] true false (by simpa using fits)
  rw [refill_result, refillEnd, Stmt.run, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, runtime, meaning, unary]
  erw [loop]
  simp [Stmt.run, Prove.Source.Typed.Term.eval, Ref.get, Ref.set,
    runtime, meaning, act, thenDo, inject]
  cases anyHit xs s <;> rfl

end Blood.Compiler.Own.Vacancies.Program
