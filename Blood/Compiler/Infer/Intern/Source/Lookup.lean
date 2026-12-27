import Blood.Compiler.Infer.Intern.Source.BorrowCode
import Blood.Compiler.Infer.Intern.Source.Record

namespace Blood.Compiler.Infer.Intern.Source.Borrow
open Prove.Source (Environment Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind thenDo inject)

set_option maxHeartbeats 3500000
set_option maxRecDepth 32768

variable {lib : Library} {ns : List Ty} {ix after : Storage} {row : Ty}
  {bs : Buckets} {slot : Nat} {id : TypeId} {out : Result}

/-- This sequence runs entirely in the linear arm. -/
theorem scanned (find : Finds lib) (fuel : Nat) (ix : Storage) (row : Ty) (fits : ns.length < 2^32) :
    scan.run (runtime lib) fuel (ix, ns, row, ()) =
      some (.returned (expected ns row).1, ix, (expected ns row).2, row, ()) := by
  cases hit : linear ns row with
  | none =>
    have nar : narrow ns.length = some ⟨ns.length⟩ := ite_eq_left fits
    simp [scan, Stmt.run, runtime, act, meaning, read, ref, Prove.Source.resolve,
      Prove.Source.Typed.Term.eval, Ref.get, Ref.set, expected, find ns row, hit, select,
      thenDo, nar, inject, unbind]
  | some id =>
    have fitsId := Nat.lt_trans (List.getElem?_eq_some_iff.mp (linear_hit hit)).choose fits
    have nar : narrow id.index = some id := ite_eq_left fitsId
    simp [scan, Stmt.run, runtime, meaning, read, ref, Prove.Source.resolve,
      Prove.Source.Typed.Term.eval, Ref.get, expected, find ns row, hit, select, nar, inject, prepend]

/-- Once an existing row is found, both table arguments are unchanged. -/
theorem found (lib : Library) (fuel : Nat) (ix : Storage) (row : Ty) (slot : Nat)
    (ns : List Ty) (fits : id.index < 2^32) :
    finish.run (runtime lib) fuel (some id, slot, lib.hash row, ix, ns, row, ()) =
      some (.returned id, some id, slot, lib.hash row, ix, ns, row, ()) := by
  have nar : narrow id.index = some id := ite_eq_left fits
  simp [finish, Stmt.run, runtime, meaning, read, ref, Prove.Source.resolve,
    Prove.Source.Typed.Term.eval, Ref.get, select, nar, inject, prepend]

/-- After publication the returned ID is the previously saved length. -/
theorem inserted (lib : Library) (fuel : Nat) (fits : ns.length < 2^32)
    (ran : lib.record (ns ++ [row]) ix (lib.hash row) slot ns.length = some after) :
    finish.run (runtime lib) fuel (none, slot, lib.hash row, ix, ns, row, ()) =
      some (.returned ⟨ns.length⟩, none, slot, lib.hash row, after, ns ++ [row], row, ()) := by
  have nar : narrow ns.length = some ⟨ns.length⟩ := ite_eq_left fits
  simp [finish, Stmt.run, runtime, act, meaning, read, ref, Prove.Source.resolve,
    Prove.Source.Typed.Term.eval, Ref.get, Ref.set, select, nar, inject, thenDo, ran, unbind]

/-- A pair binding evaluates its input once and shadows neither
mutable argument. The continuation sees the returned slot. -/
theorem probed_eq (lib : Library) (fuel : Nat) {a : Answer}
    (hit : lib.probe ns ix (key lib.hash row) = some a) :
    lookup.run (runtime lib) fuel (ix, ns, row, ()) =
      unbind (unbind (unbind (finish.run (runtime lib) fuel (a.id, a.slot, lib.hash row, ix, ns, row, ())))) := by
  simp [lookup, Stmt.run, runtime, meaning, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, ref, Prove.Source.resolve, Ref.get]
  erw [hit]
  rfl

end Blood.Compiler.Infer.Intern.Source.Borrow
