import Blood.Compiler.Signature.Code.At
import Blood.Prove.Source.Typed.Control.Walk

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls}

/-- The handle immediately preceding the current index determines
whether another decrement remains legal. -/
theorem no_handle_iff {xs : List Key} {i : Nat} (right : i < xs.length)
    (invariant : floor xs ≤ i + 1) :
    handle xs[i] = false ↔ floor xs ≤ i := by
  rw [floor_le, List.drop_eq_getElem_cons right]
  constructor
  · intro h x mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h
    · exact (floor_le xs (i+1)).mp invariant x mem
  · exact fun h => h _ (List.mem_cons_self)

/-- Parameter environment for either subsumption mode. -/
abbrev entry (ps : List ParamPath) (p : ParamPath) (pos : Nat) (through : Bool) :
    Environment Value positioned := (ps, p, pos, through, ())

/-- After decrementing to i, every entry strictly to the right of
the candidate has already been checked. -/
abbrev floorEnv (ps : List ParamPath) (p : ParamPath) (pos : Nat) (through : Bool) (i : Nat) :
    Environment Value floorScope := (i, p.steps.length, entry ps p pos through)

variable (ps : List ParamPath) (p : ParamPath) (pos : Nat) (mode : Bool)

theorem floor_guard {i : Nat} (within : i ≤ p.steps.length) (low : floor p.steps ≤ i) :
    aboveFloor.eval (meaning eq lib) (floorEnv ps p pos mode i) =
      some (decide (floor p.steps < i)) := by
  cases i with
  | zero =>
    simp [aboveFloor, Prove.Source.Typed.Term.eval, read, resolve, Ref.get, meaning,
      binary, literal, floorEnv]
  | succ i =>
    have right : i < p.steps.length := within
    have test := no_handle_iff right low
    simp [aboveFloor, crossing, pred, stepsOf, Prove.Source.Typed.Term.eval,
      read, resolve, Ref.get, meaning, unary, binary, literal, floorEnv, entry, right]
    simp only [Nat.lt_succ_iff, ← test]
    cases p.steps[i] <;> rfl

theorem run_floor (fuel : Nat) (enough : p.steps.length ≤ fuel) :
    scanFloor.run (runtime eq lib) fuel (floorEnv ps p pos mode p.steps.length) =
      some (.normal, floorEnv ps p pos mode (floor p.steps)) := by
  have low := floor_length p.steps
  let state := fun i => floorEnv ps p pos mode (p.steps.length - i)
  have last : state (p.steps.length - floor p.steps) = floorEnv ps p pos mode (floor p.steps) := by
    dsimp [state]
    rw [Nat.sub_sub_self low]
  rw [scanFloor, Stmt.run, ← last]
  apply Prove.Source.Typed.Control.repeat_count state (by omega)
  · intro i le
    dsimp only [state]
    erw [floor_guard (eq := eq) (lib := lib) ps p pos mode (Nat.sub_le _ i) (by omega)]
    simp [show floor p.steps < p.steps.length - i ↔
      i < p.steps.length - floor p.steps by omega]
  · intro i lt
    have posI : 1 ≤ p.steps.length - i := by omega
    simp [state, store, pred, Stmt.run, Prove.Source.Typed.Term.eval, floorEnv,
      read, resolve, Ref.get, Ref.set, runtime, localOnly, meaning, binary, literal,
      posI, Nat.sub_sub]

end Blood.Compiler.Signature.Code
