import Blood.Compiler.BIR.Stores.Helpers

namespace Blood.Compiler.BIR.Stores.Program
open Overlap (Bir)
open Prove.Source (resolve Ref)
open Prove.Source.Typed (Verdict)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

/-- Functional contract of the imports used directly by the guard. -/
structure Linked (lib : Imports) : Prop where
  /-- Destination type respects the final projection. -/
  place : ∀ f p, lib.place f p = p.ty f
  /-- Byte lookup includes its fallback. -/
  linear : ∀ xs t, lib.linear xs t = some (kind xs t)
  /-- Rule and location are preserved. -/
  fail : ∀ f b i r, lib.fail f b i r = some ⟨b, i, r⟩
  /-- Slot failure is independent of linearity. -/
  bound : ∀ f b i s n, lib.bound f b i s n = some (rootResult b i s n)

/-- The tag buffer can be sliced at any offset. The theorem does not
assume a singleton buffer or that the store is the first instruction. -/
structure Frame where
  /-- BIR function projected to slot types. -/
  f : List UInt32
  /-- Block position. -/
  b : Nat
  /-- Instruction position. -/
  i : Nat
  /-- Bound on the root slots. -/
  n : Nat
  /-- Table of operation tags. -/
  tags : List Tag
  /-- Cursor in the tag buffer. -/
  k : Nat
  /-- Current instruction operation. -/
  op : Op
  /-- Linearity vector. -/
  flags : List UInt8

/-- The typed environment for the guard. -/
abbrev Frame.args (a : Frame) : Prove.Source.Environment Value guardArgs :=
  (a.f, a.b, a.i, a.n, a.tags, a.k, a.op, a.flags, ())

/-- The any call is an ordered existential test even for nested projections. -/
theorem any_exact (xs : List Bir) :
    xs.anyM (m := Option) (fun s => some (select .index s).isSome) = some (xs.any isIndex) := by
  have eq : (fun s => (select .index s).isSome) = isIndex := by
    funext s
    cases s <;> rfl
  rw [← eq]
  exact List.anyM_pure (m := Option) (p := fun s => (select .index s).isSome)

variable {lib : Imports}

theorem byKind_exact (linked : Linked lib) (a : Frame) (p : Place) (k t : UInt8) (r : Rule) :
    (byKind t r).run (meaning lib) id (k, p, a.args) =
      some (if k = t then .failed (atInst a.b a.i r) else .passed) := by
  by_cases e : k = t
  · simp [byKind, report, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, resolve, Ref.get, meaning, unary, binary, literal,
      Frame.args, invoke, linked.fail, atInst, e]
  · simp [byKind, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
      read, resolve, Ref.get, meaning, binary, literal, e]

theorem order_exact (linked : Linked lib) (a : Frame) (p : Place) (k : UInt8) :
    dispatch.run
        (meaning lib) id (k, p, a.args) =
      some (classify (atInst a.b a.i) k) := by
  rw [dispatch, Prove.Source.Typed.Check.run, byKind_exact linked, byKind_exact linked]
  by_cases e : k = 2
  · subst k
    rfl
  · simp [classify, e]

/-- Check root bounds before any type lookup. -/
def inspectSpec (a : Frame) (p : Place) : Option Result := do
  if p.root.toNat ≥ a.n then return .failed (atInst a.b a.i .dimensions)
  return classify (atInst a.b a.i) (kind a.flags (← p.ty a.f))

theorem inspect_exact (linked : Linked lib) (a : Frame) (p : Place) :
    inspect.run (meaning lib) id (p, a.args) = inspectSpec a p := by
  by_cases h : p.root.toNat < a.n
  · cases dest : p.ty a.f with
    | none =>
      simp [inspect, inspectSpec, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, read, resolve, Ref.get, meaning, unary, binary, invoke,
        linked.bound, linked.place, Frame.args, rootResult, h, Nat.not_le.mpr h, dest]
    | some t =>
      simp [inspect, inspectSpec, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
        Prove.Source.Typed.Actuals.eval, read, resolve, Ref.get, meaning, unary, binary, invoke,
        linked.bound, linked.place, linked.linear, Frame.args, rootResult, h, Nat.not_le.mpr h, dest]
      exact order_exact linked a p (kind a.flags t)
  · simp [inspect, inspectSpec, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, resolve, Ref.get, meaning, unary, invoke,
      linked.bound, Frame.args, rootResult, h, Nat.le_of_not_gt h]

end Blood.Compiler.BIR.Stores.Program
