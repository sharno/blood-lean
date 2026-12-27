import Tests.Flow.Source
import Tests.Own.Decisions
import Blood.Compiler.Own.Flow.Program.Provenance

namespace Blood.Compiler.Own.Flow.Tests
open Overlap (Key)
open Surface.Tests
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open Program (Calls runtime)

/-- A bounded call stack. Exhaustion fails, while a successful query
can return an empty Option. Every imported routine checks its source. -/
def calls : Nat → Calls
  | 0, _, _, _, _ => none
  | _+1, _, _, .rootOpt, (s, r, ()) => Own.Tests.Construction.lookup s r
  | n+1, _, _, .root, env => Program.root.checked (excerpt slots 5 5) (runtime (calls n)) 0 env
  | n+1, _, _, .collapseFrom, env =>
      Program.collapseFrom.checked (excerpt slots 51 64) (runtime (calls n)) 0 env
  | n+1, _, _, .extend, env => Program.extend.checked (excerpt slots 17 23) (runtime (calls n)) 0 env
  | n+1, _, _, .locate, env => Program.locate.checked (excerpt formals 2 6) (runtime (calls n)) 0 env
  | n+1, _, _, .isRef, env => Program.isRef.checked (excerpt handles 4 6) (runtime (calls n)) 0 env
  | n+1, _, _, .pathHandle, env =>
      Program.pathHandle.checked (excerpt queries 2 5) (runtime (calls n)) 0 env
  | n+1, _, _, .behind, (d, i, ()) =>
      (Program.ancestors .reference).checked (excerpt sources 2 9)
        (runtime (calls n)) d.tree.paths.length (d, i, ())
  | n+1, _, _, .via .value, env =>
      (Program.via .value).checked (excerpt formals 10 13) (runtime (calls n)) 0 env
  | n+1, _, _, .via .slot, env =>
      (Program.via .slot).checked (excerpt formals 17 20) (runtime (calls n)) 0 env
  | n+1, _, _, .held, env =>
      Program.held.checked (excerpt Signature.Tests.source 304 306) (runtime (calls n)) 0 env

theorem roots (n : Nat) : Program.Roots (calls (n+1)) := by
  intro d r
  exact Own.Tests.Construction.lookup_ok d r

theorem walks (n : Nat) : Program.Walks (calls (n+2)) := by
  constructor
  · intro d r
    rw [calls, Routine.checked_eq (fn := Program.root) root_source]
    exact Program.run_root (roots n) d r
  · intro d i xs
    rw [calls, Routine.checked_eq (fn := Program.extend) extend_source]
    exact Program.run_extend d i xs

theorem classifies (n : Nat) : Program.Classifies (calls (n+1)) := by
  constructor
  · intro h
    rw [calls, Routine.checked_eq (fn := Program.isRef) isRef_source]
    exact Program.run_isRef h
  · intro d i
    rw [calls, Routine.checked_eq (fn := Program.pathHandle) pathHandle_source]
    exact Program.run_handle d i

theorem inspects (n : Nat) : Program.Inspects (calls (n+3)) := by
  refine ⟨classifies (n+2), ?_, ?_⟩
  · intro d input xs
    rw [calls, Routine.checked_eq (fn := Program.locate) locate_source]
    exact Program.run_locate (walks n) d input xs
  · intro d i
    rw [calls, Routine.checked_eq (fn := Program.ancestors .reference) behind_source]
    exact Program.run_ancestors (classifies (n+1)) _ d i

theorem via (n : Nat) : Program.Via (calls (n+4)) := by
  intro a d input xs
  dsimp only
  cases a with
  | value =>
    rw [calls, Routine.checked_eq (fn := Program.via .value) value_source]
    exact Program.run_via (inspects n) _ _ _ _
  | slot =>
    rw [calls, Routine.checked_eq (fn := Program.via .slot) slot_source]
    exact Program.run_via (inspects n) _ _ _ _

theorem held (n : Nat) : Program.Held (calls (n+5)) := by
  intro d input xs a
  dsimp only
  rw [calls, Routine.checked_eq (fn := Program.held) held_source]
  exact Program.run_held (via n) d input xs a

/-- Entry point at a proved sufficient call depth, independent of
the number of projections and the number of physical ancestors. -/
def sourceOf (d : Domains) (kind : LoanKind) (input : UInt32) (xs : List Key) (a : Access) :=
  Program.origin.checked (excerpt Signature.Tests.source 313 316) (runtime (calls 5)) 0
    (d, kind, input, xs, a.slotAddr, ())

theorem source_eq (d : Domains) (kind : LoanKind) (input : UInt32) (xs : List Key) (a : Access) :
    sourceOf d kind input xs a = (origin d kind input xs a).map Signature.Sources.embed := by
  rw [sourceOf, Routine.checked_eq (fn := Program.origin) origin_source]
  exact Program.run_origin (held 0) d kind input xs a

/-- The read-only view walk shares the path handle import. -/
def behindView (d : Domains) (i : Id) :=
  (Program.ancestors .view).checked (excerpt sources 11 18)
    (runtime (calls 1)) d.tree.paths.length (d, i, ())

theorem behind_view_eq (d : Domains) (i : Id) : behindView d i = behind d .view i := by
  rw [behindView, Routine.checked_eq (fn := Program.ancestors .view) view_source]
  exact Program.run_ancestors (classifies 0) _ d i

end Blood.Compiler.Own.Flow.Tests
