import Blood.Compiler.Infer.Intern.Source.Borrow
import Tests.Infer.Intern.Record

namespace Blood.Compiler.Infer.Tests.Intern
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Source
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- The public borrowed method on the pinned TypeInterner. -/
def borrowText := include_str "../../../bridge/upstream/ty_ix_intern_borrowed.blood"

theorem borrow_syntax : Surface.parse borrowText = some Borrow.code.erase := by decide +kernel

/-- Invoke the parsed method with only source-checked helpers linked. -/
def call (hash : Hash) (ns : List Ty) (ix : Storage) (row : Ty) : Option Result := do
  let (id, after, nodes, _, ()) ← Borrow.code.checkedMut borrowText (runtime (linked hash)) 0 (ix, ns, row, ())
  return ⟨id, nodes, after⟩

variable {hash : Hash} {ns : List Ty} {ix : Storage} {row : Ty} {out : Result}

/-- Execute through source checks from the outer method down to the
physical loops. No hypothesis about an imported procedure remains. -/
theorem call_eq (space : ns.length < 2^32) (ok : Attached hash ns ix) :
    call hash ns ix row = borrow hash ns ix row := by
  obtain ⟨result, ran, _⟩ := borrow_correct space ok row
  rw [call, Routine.checkedMut_eq borrow_syntax,
    Borrow.run (linked_sync hash) (search_finds hash) (search_probes hash) (linked_record hash)
      0 space ok ran, ran]
  rfl

/-- A legal caller always gets the first equal row or a single append
and an index it can use for the following operation. -/
theorem correct (space : ns.length < 2^32) (ok : Attached hash ns ix) (row : Ty) :
    ∃ result, call hash ns ix row = some result ∧ Correct hash ns row result := by
  rw [call_eq space ok]
  exact borrow_correct space ok row

/-- Reusing that state for the same type returns its original ID,
including the transition out of linear mode. -/
theorem again (space : ns.length < 2^32) (ok : Attached hash ns ix)
    (ran : call hash ns ix row = some out) (room : out.nodes.length < 2^32) :
    ∃ after, call hash out.nodes out.index row = some ⟨out.id, out.nodes, after⟩ ∧
      Attached hash out.nodes after := by
  obtain ⟨result, done, valid⟩ := correct space ok row
  rw [ran] at done
  cases done
  simp only [call_eq room valid.ready]
  exact valid.again room

end Blood.Compiler.Infer.Tests.Intern
