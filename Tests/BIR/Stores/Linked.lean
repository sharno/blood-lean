import Tests.BIR.Stores.Source
import Blood.Compiler.BIR.Stores.Result

namespace Blood.Compiler.BIR.Stores.Tests
open Surface.Tests (excerpt)
open Program
open Prove.Source.Typed (Function)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

/-- Leaf definitions run in the empty function environment. -/
def leaves : Imports where
  proj := fun s => proj.checked (excerpt types 1 6) (meaning {}) (s, ())
  fail := fun f b i r => failure.checked diagnostic (meaning {}) (f, b, i, r, ())
  linear := fun xs t => linear.checked (excerpt verifier 1 1) (meaning {}) (xs, t, ())

/-- The bound checker imports own_fail and place_ty imports proj_ty. -/
def calls : Imports := { leaves with
  bound := fun f b i s n =>
    bound.checkedDecl .priv "own_slot_bound" (excerpt verifier 2 4) (meaning leaves)
      id (f, b, i, s, n, ())
  place := fun f p => place.checked (excerpt types 11 15) (meaning leaves) (f, p, ()) }

theorem fail_correct (f : List UInt32) (b i : UInt32) (r : Rule) :
    leaves.fail f b i r = some ⟨b, i, r⟩ := by
  dsimp only [leaves]
  rw [Function.checked_eq (fn := failure) failure_source]
  exact failure_exact ..

theorem linked : Linked calls := by
  constructor
  · intro f p
    dsimp only [calls]
    rw [Function.checked_eq (fn := place) place_source]
    apply place_exact
    intro s
    dsimp only [leaves]
    rw [Function.checked_eq (fn := proj) proj_source]
    exact proj_exact ..
  · intro xs t
    dsimp only [calls, leaves]
    rw [Function.checked_eq (fn := linear) linear_source]
    exact linear_exact ..
  · exact fail_correct
  · intro f b i s n
    dsimp only [calls]
    rw [Prove.Source.Typed.Check.checkedDecl, ite_eq_left bound_source]
    exact bound_exact _ fail_correct ..

/-- Check the retained source fragment before interpreting its condition. -/
def check (a : Frame) : Option Result :=
  guardCode.checked (excerpt verifier 5 11) (meaning calls) id a.args

theorem check_eq (a : Frame) : check a = a.spec := by
  rw [check, Prove.Source.Typed.Check.checked, ite_eq_left guard_source]
  exact guard_exact linked a

/-- Restriction to the tag and opcode of a StorePlace in a function. -/
def store (slots : List UInt32) (flags : List UInt8) (s : Store) : Option Result :=
  check (forStore slots flags s)

theorem store_eq (slots : List UInt32) (flags : List UInt8) (s : Store) :
    store slots flags s = s.judge slots flags := by
  rw [store, check, Prove.Source.Typed.Check.checked, ite_eq_left guard_source]
  exact store_exact linked slots flags s

/-- Classify arbitrary inputs using the parsed guard and parsed helper calls. -/
theorem fillOccupied_iff {slots : List UInt32} {flags : List UInt8} {s : Store} :
    store slots flags s = some (.failed (s.fault .fillOccupied)) ↔
    s.place.steps.any isIndex = true ∧ s.place.root.toNat < slots.length ∧
      ∃ t, s.place.ty slots = some t ∧ flags[t.toNat]? = some 1 := by
  rw [store_eq, Store.occupied_iff]

theorem dimensions_iff {slots : List UInt32} {flags : List UInt8} {s : Store} :
    store slots flags s = some (.failed (s.fault .dimensions)) ↔
    s.place.steps.any isIndex = true ∧ (s.place.root.toNat ≥ slots.length ∨
      ∃ t, s.place.ty slots = some t ∧ flags[t.toNat]? = some 2) := by
  rw [store_eq, Store.dimensions_iff]

/-- Changing only the ownership annotation leaves the result unchanged. -/
theorem note_irrelevant (slots : List UInt32) (flags : List UInt8) (s : Store) (n : Note) :
    store slots flags { s with note := n } = store slots flags s := rfl

/-- Execute the source guard on all stores in traversal order, propagating
the first failure. Other verifier checks are outside this replay. -/
def replay (a : Snapshot) : Option Result :=
  a.stores.foldlM (fun result s => match result with
    | .passed => store a.slots a.flags s
    | .failed e => some (.failed e)) .passed

theorem replay_eq (a : Snapshot) : replay a = a.replay := by
  rw [replay, Snapshot.replay]
  have eq : store a.slots a.flags = fun s => s.judge a.slots a.flags :=
    funext (store_eq _ _)
  rw [eq]
  rfl

end Blood.Compiler.BIR.Stores.Tests
