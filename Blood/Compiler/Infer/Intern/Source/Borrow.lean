import Blood.Compiler.Infer.Intern.Source.Lookup
import Blood.Compiler.Infer.Intern.Source.Sync

namespace Blood.Compiler.Infer.Intern.Source.Borrow
open Prove.Source (Environment Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind thenDo inject)

set_option maxHeartbeats 3500000
set_option maxRecDepth 32768

variable {lib : Library} {ns : List Ty} {ix after : Storage} {row : Ty}
  {bs : Buckets} {slot : Nat} {id : TypeId} {out : Result}

/-- The physical probe justifies the checked ordinal on a hit and the
checked bucket write on a miss. Both branches observe the synced state. -/
theorem looked (probe : Probes lib) (publish : Record.Linked lib) (fuel : Nat)
    (fits : ns.length < 2^32) (ok : Prepared lib.hash ns bs)
    (ran : hashed lib.hash ns (storage lib.hash ns bs) row = some out) :
    lookup.run (runtime lib) fuel (storage lib.hash ns bs, ns, row, ()) =
      some (.returned out.id, out.index, out.nodes, row, ()) := by
  obtain ⟨a, searched, _⟩ := ok.search ok.room row
  have hit : (Frame.mk ns (storage lib.hash ns bs).hashes (storage lib.hash ns bs).buckets).probe
      (key lib.hash row) = some a := searched
  have actual := probe (ix := storage lib.hash ns bs) ok.capacity hit
  rw [probed_eq lib fuel actual]
  simp only [hashed, hit, Option.bind_eq_bind, Option.bind_some] at ran
  cases a with
  | found i id =>
    cases ran
    have read : ns[id.index]? = some row := (terminal searched).2.2
    have repr := Nat.lt_trans (List.getElem?_eq_some_iff.mp read).choose fits
    simp only [Answer.id, Answer.slot, found lib fuel _ row i ns repr]
    rfl
  | gap i =>
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ran
    obtain ⟨after, added, rfl⟩ := ran
    have gap : bs[i]? = some none := terminal searched
    have stored := publish (ix := storage lib.hash ns bs) fits (by simp [storage])
      ok.bounded (List.getElem?_eq_some_iff.mp gap).choose added
    simp only [Answer.id, Answer.slot, inserted lib fuel fits stored]
    rfl

/-- The guard has already updated the receiver when the branch starts. -/
theorem guarded {mode : Mode} (row : Ty) (ran : lib.sync ns ix = some (mode, after)) :
    act lib useScan (ix, ns, row, ()) = some (decide (mode = .scan), after, ns, row, ()) := by
  simp [useScan, act, meaning, read, ref, Prove.Source.resolve, Prove.Source.Typed.Term.eval,
    Ref.get, Ref.set, ran]

/-- The model is used here only as a specification of the return
value and both mutable arguments. The proof links each call site. -/
theorem run (syncs : Sync.Linked lib) (find : Finds lib) (probe : Probes lib)
    (publish : Record.Linked lib) (fuel : Nat) (fits : ns.length < 2^32)
    (ok : Attached lib.hash ns ix) (ran : borrow lib.hash ns ix row = some out) :
    code.runMut (runtime lib) fuel (ix, ns, row, ()) = some (out.id, out.index, out.nodes, row, ()) := by
  obtain ⟨_, synchronized, ready⟩ := sync_correct (Nat.le_of_lt fits) ok
  have actual := syncs (Nat.le_of_lt fits) ok synchronized
  rw [code, Routine.runMut]
  simp only [Stmt.run, runtime]
  cases ready with
  | scan small =>
    have result : out = ⟨(expected ns row).1, (expected ns row).2, empty⟩ := by
      cases hit : linear ns row <;> simp [borrow, synchronized, hit] at ran <;>
        simp [expected, hit, ← ran]
    subst out
    erw [guarded row actual]
    simp only [decide_true, Option.bind_eq_bind, Option.bind_some, meaning, id_eq, ↓reduceIte]
    erw [scanned find fuel empty row fits]
    rfl
  | hashed good =>
    simp only [borrow, synchronized, Option.bind_eq_bind, Option.bind_some] at ran
    erw [guarded row actual]
    simp only [Option.bind_eq_bind, Option.bind_some, meaning, id_eq, decide_false, reduceCtorEq,
      Bool.false_eq_true, ↓reduceIte, Option.pure_def, thenDo]
    erw [looked probe publish fuel fits good ran]
    rfl

end Blood.Compiler.Infer.Intern.Source.Borrow
