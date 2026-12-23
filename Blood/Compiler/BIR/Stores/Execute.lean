import Blood.Compiler.BIR.Stores.Guard

namespace Blood.Compiler.BIR.Stores.Program
open Prove.Source (resolve Ref)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {lib : Imports}

theorem index_exact (lib : Imports) (a : Frame) (p : Place) :
    hasIndex.eval (meaning lib) (p, a.args) = some (p.steps.any isIndex) := by
  change Option.bind (p.steps.anyM (m := Option) fun s => some (select .index s).isSome)
    (fun b => some b) = _
  rw [any_exact]
  rfl

/-- Untagged operations, non-store opcodes and unindexed stores all
fall through without asking for a valid root slot. -/
def Frame.spec (a : Frame) : Option Result := do
  let tag ← a.tags[a.k]?
  match tag, a.op with
  | .projected, .store p =>
    if p.steps.any isIndex then inspectSpec a p else return .passed
  | .projected, .other | .whole, _ | .other, _ => return .passed

theorem guard_exact (linked : Linked lib) (a : Frame) :
    guardCode.run (meaning lib) id a.args = a.spec := by
  cases ht : a.tags[a.k]? with
  | none =>
    simp [Frame.spec, guardCode, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
      read, resolve, Ref.get, meaning, unary, binary, Frame.args, ht]
  | some tag =>
    cases tag with
    | other | whole =>
      simp [Frame.spec, guardCode, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
        read, resolve, Ref.get, meaning, unary, binary, Frame.args, ht, select]
    | projected =>
      cases ho : a.op with
      | other =>
        simp [Frame.spec, guardCode, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
          read, resolve, Ref.get, meaning, unary, binary, Frame.args, ht, select, ho]
      | store p =>
        simp [Frame.spec, guardCode, Prove.Source.Typed.Check.run, Prove.Source.Typed.Term.eval,
          read, resolve, Ref.get, meaning, unary, binary, Frame.args, ht, select, ho,
          Prove.Source.Typed.prepend]
        rw [← ho]
        change Option.bind (hasIndex.eval (meaning lib) (p, a.args))
            (fun x => if x then inspect.run (meaning lib) id (p, a.args) else some .passed) = _
        rw [index_exact, inspect_exact linked]
        simp

/-- Instantiate the verifier loop with the tag derived from the operation.
The singleton buffer represents the one tag read by this excerpt. -/
def forStore (slots : List UInt32) (flags : List UInt8) (s : Store) : Frame :=
  ⟨slots, s.block.toNat, s.inst.toNat, slots.length, [s.place.tag], 0, .store s.place, flags⟩

theorem at_store (s : Store) : atInst s.block.toNat s.inst.toNat = s.fault := by
  funext r
  simp [atInst, Store.fault]

theorem store_exact (linked : Linked lib) (slots : List UInt32) (flags : List UInt8) (s : Store) :
    guardCode.run (meaning lib) id (forStore slots flags s).args = s.judge slots flags := by
  rw [guard_exact linked]
  cases h : s.place.steps with
  | nil => simp [forStore, Frame.spec, Place.tag, Store.judge, h]
  | cons x xs =>
    simp [forStore, Frame.spec, Place.tag, Store.judge, inspectSpec, h, at_store]
    split <;> simp_all
    grind

end Blood.Compiler.BIR.Stores.Program
