import Blood.Compiler.Own.Flow.Program.Ancestors

namespace Blood.Compiler.Own.Flow.Program
open Overlap (Key)
open Raw (State)
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Routine Output Outcome)
open Surface (Expr)
open Prove.Source.Typed.Control (forRange repeatMatch resume unbind thenDo inject)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Calls}

/-- A checked physical root lookup, including the sparse table defaults. -/
def Roots (lib : Calls) : Prop :=
  ∀ d r, lib .rootOpt (d, r, ()) = some (State.rootOpt d r)

theorem run_root (ok : Roots lib) (d : Domains) (r : Root) :
    root.run (runtime lib) 0 (d, r, ()) = some (d.tree.rootOpt r) := by
  simp [root, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning, unary,
    inject, ok _ _]

/-- Both path operations used by own_param_path. -/
structure Walks (lib : Calls) : Prop where
  /-- Local root via flow_root. -/
  root : ∀ d r, lib .root (d, r, ()) = some (d.tree.rootOpt r)
  /-- Step vector via flow_extend. -/
  extend : ∀ d i xs, lib .extend (d, i, xs, ()) = some (follow d.tree i xs)

theorem run_locate (ok : Walks lib) (d : Domains) (input : UInt32) (xs : List Key) :
    locate.run (runtime lib) 0 (d, input, xs, ()) = some (Flow.locate d.tree input.toNat xs) := by
  cases h : d.tree.rootOpt (.local input.toNat) <;>
    simp [locate, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning,
      unary, Raw.Source.unary, literal, Raw.Source.literal, UInt32.toNat_lt_size,
      ok.root, ok.extend, inject, unwrap, unbind, Flow.locate, h]

/-- Link the two independent chains of imports for the loan test. -/
structure Inspects (lib : Calls) : Prop extends Classifies lib where
  /-- Formal lookup either identifies the path or reports a miss. -/
  locate : ∀ d input xs,
    lib .locate (d, input, xs, ()) = some (Flow.locate d.tree input.toNat xs)
  /-- The strict prefix test has the same read-failure behavior as the model. -/
  behind : ∀ d i, lib .behind (d, i, ()) = Flow.behind d .reference i

theorem run_via (ok : Inspects lib) (d : Domains) (input : UInt32) (xs : List Key) (a : Access) :
    (via a).run (runtime lib) 0 (d, input, xs, ()) = Flow.held d input xs a := by
  cases found : Flow.locate d.tree input.toNat xs with
  | none =>
    simp [via, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning, literal,
      Raw.Source.literal, inject, ok.locate, unwrap, Flow.held, found]
  | some i =>
    cases a <;> cases own : Test.reference.accept (d.handle i) <;>
      cases h : Flow.behind d .reference i <;>
      simp [via, viaTest, accepts, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning, inject,
        ok.locate, ok.isRef, ok.handle, ok.behind, unwrap, unbind, Flow.held, selfHeld, found, own, h]

/-- Both modes are checked on identical inputs. -/
def Via (lib : Calls) : Prop :=
  ∀ a d input xs, lib (.via a) (d, input, xs, ()) = Flow.held d input xs a

theorem run_held (ok : Via lib) (d : Domains) (input : UInt32) (xs : List Key) (a : Access) :
    held.run (runtime lib) 0 (d, input, xs, a.slotAddr, ()) = Flow.held d input xs a := by
  cases a <;> cases h : Flow.held d input xs _ <;>
    simp [held, procedure, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning, inject,
      ok _ _ _ _, Access.slotAddr, h]

/-- The sole direct dependency of sg_param_source. -/
def Held (lib : Calls) : Prop :=
  ∀ d input xs a, lib .held (d, input, xs, Access.slotAddr a, ()) = Flow.held d input xs a

theorem run_origin (ok : Held lib) (d : Domains) (kind : LoanKind) (input : UInt32)
    (xs : List Key) (a : Access) :
    origin.run (runtime lib) 0 (d, kind, input, xs, a.slotAddr, ()) =
      (Flow.origin d kind input xs a).map Signature.Sources.embed := by
  cases kind with
  | «mut» => rfl
  | view =>
    cases h : Flow.held d input xs a with
    | none =>
      simp [origin, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning,
        select, ok d input xs a, Flow.origin, h]
    | some b =>
      cases b <;>
        simp [origin, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval,
          Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get, runtime, meaning,
          select, unary, binary, unbind, inject, ok d input xs a, Flow.origin, h,
          Signature.Sources.embed, Signature.Sources.Program.Tag.make]

end Blood.Compiler.Own.Flow.Program
