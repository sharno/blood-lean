import Blood.Compiler.Infer.Unify.Probe.Correspondence
import Tests.Infer.Unify.ProbeSource
import Tests.Infer.Unify.Primitives

namespace Blood.Compiler.Infer.Tests.Read
open Unify
open Occurs (State)
open Prove.Source.Typed.Control (Query Routine Runtime)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Use the checked nominal helper in the Boolean guards. -/
def withCalls (lib : Probe.Library) (calls : PureCalls) : Runtime Probe.actions where
  toMeaning := { Source.meaning with invoke := calls }
  act := Probe.act lib
  items := Empty.elim
  payload := Empty.elim

/-- The vector declaration uses only the scalar child component. -/
def vectorWith (lib : Probe.Library) : Probe.CheckList := fun s ns sigs m xs ys n =>
  (Probe.vector.checkedMut readAllText (Query.runtime (Probe.runtime lib)) 0
    (Probe.listEnv ns sigs xs ys n s m)).map fun (yes, post, _, _, next, _) => (yes, post, next)

theorem vector_eq (lib : Probe.Library) : vectorWith lib = Probe.all lib.child := by
  funext s ns sigs m xs ys n
  rw [vectorWith, Routine.checkedMut_eq read_all_source, Probe.vector_eq]
  cases Probe.all lib.child s ns sigs m xs ys n <;> rfl

/-- Resolve, strip, charge and recurse through the checked imports. -/
def base (child : Probe.Check) : Probe.Library where
  resolve := fun s ns t => (resolve s.arena ns t).map fun (x, a) => (x, ⟨a, s.scratch⟩)
  strip := stripView
  spend := memoizePair
  child := child
  list := Probe.all child

/-- Both the vector and scalar cases use the same child depth. -/
def library (child : Probe.Check) : Probe.Library :=
  { base child with list := vectorWith (base child) }

/-- Interpret the entire parsed scalar comparison with its mutable memo. -/
def scalarWith (lib : Probe.Library) (calls : PureCalls) : Probe.Check := fun s ns sigs m l r n =>
  (Probe.scalar.checkedMut readAtText (Query.runtime (withCalls lib calls)) 0
    (Probe.initial ⟨ns, sigs, l, r, .read⟩ n s m)).map fun (yes, post, _, _, next, _) =>
      (yes, post, next)

/-- The named and variant arms use the parsed nominal lookup. -/
def scalar (lib : Probe.Library) : Probe.Check := scalarWith lib checkedMake

theorem scalar_eq (lib : Probe.Library) (s : State) (ns : List Ty) (sigs : Signatures)
    (m : Memo) (l r : TypeId) (n : Nat) :
    scalar lib s ns sigs m l r n = Probe.run lib ⟨ns, sigs, l, r, .read⟩ s m n := by
  rw [scalar, checkedMake_eq, scalarWith]
  unfold Routine.checkedMut
  rw [ite_eq_left read_at_source]
  erw [Probe.scalar_eq lib]
  cases Probe.run lib ⟨ns, sigs, l, r, .read⟩ s m n <;> rfl

/-- Interpreter depth is separate from the program's explicit budget.
One extra step suffices to evaluate the zero-budget branch. -/
def recurse : Nat → Probe.Check
  | 0 => fun _ _ _ _ _ _ _ => none
  | k+1 => scalar (library (recurse k))

variable {s : State} {ns : List Ty} {n k : Nat}

theorem heads (marked : s.arena.table.marks ≠ [])
    (hops : ns.length + s.arena.table.rows.slots.length < 2^64) (child : Probe.Check) (t : TypeId) :
    Probe.lookup (library child) s ns t = some (Hint.head s.arena ns t, s) := by
  simp [Probe.lookup, library, base, resolve_eq s.arena ns t hops,
    (s.arena.resolve_preserves ns t).marked marked, stripView_eq, Hint.head]

/-- Termination and receiver preservation do not require an acyclic
graph. Even on a cycle the probe returns an actual Boolean. -/
theorem correct (marked : s.arena.table.marks ≠ [])
    (hops : ns.length + s.arena.table.rows.slots.length < 2^64) (room : n < k) :
    Probe.Correct (recurse k) s ns n := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    intro sigs m l r
    rw [recurse, scalar_eq]
    cases n with
    | zero => exact .no m
    | succ n =>
      exact Probe.Correct.succ (lib := library (recurse k)) (g := ⟨ns, sigs, l, r, .read⟩)
        (ih (Nat.lt_of_succ_lt_succ room)) (vector_eq (base (recurse k)))
        (heads marked hops _) memoizePair_eq m

/-- The outer declaration initializes the cache and passes exactly
the body length. The final private cache is unobservable. -/
def same : Primitives.Probe := fun s ns sigs l r =>
  let lib := library (recurse (ns.length + 1))
  (Probe.outer.checkedMut readText (Query.runtime (Probe.runtime lib)) 0
    (s, ns, sigs, l, r, ())).map fun (answer, post, _) => (answer, post)

theorem same_eq (marked : s.arena.table.marks ≠ [])
    (hops : ns.length + s.arena.table.rows.slots.length < 2^64)
    (sigs : Signatures) (l r : TypeId) :
    same s ns sigs l r =
      some ((Hint.probe s.arena ns.length .fresh ⟨ns, sigs, l, r, .read⟩).isSome, s) := by
  let lib := library (recurse (ns.length + 1))
  dsimp only [same]
  rw [Routine.checkedMut_eq read_source, Probe.outer_eq lib ⟨ns, sigs, l, r, .read⟩]
  rw [Option.map_map]
  exact (correct marked hops (Nat.lt_succ_self ns.length) sigs .fresh l r).outer

theorem satisfies : Primitives.Correct same :=
  fun ok room => same_eq ok.marked room.room.hops

end Blood.Compiler.Infer.Tests.Read
