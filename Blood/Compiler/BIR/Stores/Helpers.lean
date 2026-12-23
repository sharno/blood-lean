import Blood.Compiler.BIR.Stores.Code

namespace Blood.Compiler.BIR.Stores.Program
open Overlap (Bir)
open Prove.Source.Typed (Verdict)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem proj_exact (lib : Imports) (s : Bir) :
    proj.body.run (meaning lib) (s, ()) = some (hopTy s) := by
  cases s <;> rfl

theorem failure_exact (lib : Imports) (f : List UInt32) (b i : UInt32) (r : Rule) :
    failure.body.run (meaning lib) (f, b, i, r, ()) = some (Fault.mk b i r) := rfl

theorem linear_exact (lib : Imports) (flags : List UInt8) (t : UInt32) :
    linear.body.run (meaning lib) (flags, t, ()) = some (kind flags t) := by
  by_cases h : t.toNat < flags.length
  · simp [linear, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
      Prove.Source.resolve, Prove.Source.Ref.get, meaning, unary, binary, h,
      kind]
  · simp [linear, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
      Prove.Source.resolve, Prove.Source.Ref.get, meaning, unary, binary, h, literal,
      kind]

/-- The wrap attribute on place_ty is immaterial: subtraction is evaluated
only once a last hop exists. No access to the root's type occurs then. -/
theorem place_exact (lib : Imports) (ok : ∀ s, lib.proj s = some (hopTy s))
    (f : List UInt32) (p : Place) :
    place.body.run (meaning lib) (f, p, ()) = p.ty f := by
  by_cases empty : p.steps = []
  · simp [place, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
      Prove.Source.resolve, Prove.Source.Ref.get, meaning, unary, binary, literal, empty,
      Place.ty]
  have len : 1 ≤ p.steps.length := by
    cases hp : p.steps <;> simp_all
  have last := List.getLast?_eq_some_getLast empty
  have access := last
  rw [List.getLast?_eq_getElem?] at access
  simp [place, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    Prove.Source.resolve, Prove.Source.Ref.get, meaning, unary, binary, literal, empty, len,
    Place.ty, last, access,
    Prove.Source.Typed.Actuals.eval, invoke, ok]

/-- The precise coordinates of a failure from the loop body. -/
def atInst (b i : Nat) (r : Rule) : Fault := ⟨b.toUInt32, i.toUInt32, r⟩

/-- The guard propagates this outcome before reading linear_types. -/
def rootResult (b i : Nat) (root : UInt32) (n : Nat) : Result :=
  if root.toNat < n then .passed else .failed (atInst b i .dimensions)

theorem bound_exact (lib : Imports)
    (ok : ∀ f b i r, lib.fail f b i r = some ⟨b, i, r⟩)
    (f : List UInt32) (b i : Nat) (root : UInt32) (n : Nat) :
    bound.run (meaning lib) id (f, b, i, root, n, ()) = some (rootResult b i root n) := by
  by_cases h : root.toNat < n
  · simp [bound, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval, read,
      Prove.Source.resolve, Prove.Source.Ref.get, meaning, unary, binary, rootResult, h,
      Nat.not_le.mpr h]
  · simp [bound, report, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, read, Prove.Source.resolve, Prove.Source.Ref.get,
      meaning, unary, binary, rootResult, h, Nat.le_of_not_gt h, literal, invoke, ok, atInst]

end Blood.Compiler.BIR.Stores.Program
