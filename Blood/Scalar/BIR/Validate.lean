import Blood.Scalar.BIR.Walk
import Blood.Scalar.BIR.Lift
import Blood.Scalar.Batch
import Blood.Compiler.BIR.Wire.Transport
import Blood.Compiler.Ownership.Safety

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

/-- Source agreement for an independently lifted program does not need
a target or a separate graph transcript. -/
def Program.checkSource (p : Program) (d : Definition) (fuel : Nat) : Bool :=
  p.name == d.name && p.mode == d.mode && p.signature == some d.abi &&
  p.guards d.abi fuel && Recover.check d p.body fuel

/-- Source-only validation remains useful before LLVM is available. -/
theorem Program.source_correct {p : Program} {d : Definition} {n : Nat}
    (ok : p.checkSource d n = true) (a : Inputs d.abi) (outside extra : Nat) :
    p.eval (memory d.abi a outside) (n + extra) = some (answer (d.call a)) := by
  simp only [checkSource, Bool.and_eq_true] at ok
  obtain ⟨_, bin, ref⟩ := Program.correct ok.1.2 a outside (n + extra)
  rw [Program.eval, bin, ← ref]
  exact graph_more (Recover.correct ok.2 a outside) extra

/-- The same bytes must reproduce the exact graph, with a certificate
for the combined ownership semantics and every removed guard. -/
def matchesProgram (budget : Budget) (t : Translation) (p : Program) : Bool :=
  p.name == t.src.name && p.mode == t.src.mode && p.signature == some t.src.abi &&
  p.body == t.ir &&
  (Ownership.verify (.plain p.body) .transfer budget.ownership).isSome &&
  p.guards t.src.abi budget.graph

/-- Require the external name and the name inside the wire to agree. -/
def checkRow (budget : Budget) (t : Translation) (a : Wire.Artifact) : Bool :=
  a.name == t.src.name && (read a.bytes).any (matchesProgram budget t)

/-- A checked source, graph, serialized library and LLVM function. -/
structure Linked (budget : Budget) (t : Translation) (a : Wire.Artifact) (p : Program) : Prop where
  /-- The original source, graph and LLVM validation. -/
  translation : t.ValidAt budget
  /-- Replaying the independent decoder on these bytes yields this program. -/
  input : read a.bytes = some p
  /-- The transport and linked symbol refer to this source. -/
  symbol : a.name = t.src.name ∧ p.name = t.src.name
  /-- Immutable argument convention and arithmetic policy agree. -/
  signature : p.signature = some t.src.abi ∧ p.mode = t.src.mode
  /-- Restoring guards gives exactly the validated graph. -/
  reference : p.body = t.ir
  /-- Read, write, loan, transfer and discharge obligations. -/
  ownership : Nonempty (Ownership.Verified (.plain p.body) .transfer)
  /-- Both machines reach the same state at every block boundary. -/
  agree : ∀ (args : Inputs t.src.abi) (outside fuel : Nat),
    Agree p fuel (Machine.start p.body (memory t.src.abi args outside))

variable {t : Translation} {budget : Budget} {a : Wire.Artifact} {p : Program}

theorem linked (valid : t.ValidAt budget) (ok : checkRow budget t a = true) :
    ∃ p, Linked budget t a p := by
  simp only [checkRow, matchesProgram, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at ok
  obtain ⟨outer, p, found, ⟨⟨⟨⟨name, mode⟩, abi⟩, same⟩, checked⟩, guards⟩ := ok
  exact ⟨p, valid, found, ⟨outer, name⟩, ⟨abi, mode⟩, same,
    ⟨(Ownership.verify (.plain p.body) .transfer budget.ownership).get checked⟩,
    Program.correct guards⟩

/-- An independently decoded certificate accounts for all bytes and
retains the table and frame proofs used to lift them. -/
theorem Linked.exact (link : Linked budget t a p) :
    ∃ c : Wire.Checked .library a.bytes, lift c = some p ∧
      a.bytes = (Wire.envelope .library).pack c.program := from_bytes link.input

/-- The same linked body satisfies the unified safety theorem even at
instruction boundaries inside a block. -/
theorem Linked.sound (link : Linked budget t a p)
    {trace : List Op} {pc i : Nat} {s : Cleanup.State}
    (ran : Ownership.Reached (.plain p.body) trace pc i s) :
    Ownership.Sound (.plain p.body) .transfer trace pc i s := by
  obtain ⟨v⟩ := link.ownership
  exact v.sound ran

/-- All four interpretations agree on every input, for independent
budgets and arbitrary backing data outside a live slice. A failed
precondition of a specialized instruction would give none. -/
theorem Linked.correct (link : Linked budget t a p) (args : Inputs t.src.abi)
    (outside graphExtra birExtra llvmExtra : Nat) :
    graphAt t.ir (memory t.src.abi args outside) (budget.graph + graphExtra) =
      some (answer (t.src.call args)) ∧
    p.eval (memory t.src.abi args outside) (budget.graph + birExtra) =
      some (answer (t.src.call args)) ∧
    t.dst.eval (budget.llvm + llvmExtra) (t.args args) = some (answer (t.src.call args)) := by
  obtain ⟨graph, target⟩ := link.translation.runs args outside graphExtra llvmExtra
  obtain ⟨_, bin, ref⟩ := link.agree args outside (budget.graph + birExtra)
  refine ⟨graph, ?_, target⟩
  rw [Program.eval, bin, ← ref, link.reference]
  exact (link.translation.runs args outside birExtra llvmExtra).1

/-- Check all and only the ordered BIR modules corresponding to a
source file. The original graph and LLVM fixtures are untrusted inputs. -/
def validate (budget : Budget) (files : Batch.Files) (rows : List Wire.Artifact) : Bool :=
  (Batch.assemble files).any fun ts =>
    Batch.check budget files ts && Wire.Layout.aligned (checkRow budget) ts rows

/-- The source batch and wire transcript have equal cardinality and
correspond row by row, including every exit behavior. -/
structure Certified (budget : Budget) (files : Batch.Files) (rows : List Wire.Artifact)
    (ts : List Translation) : Prop where
  /-- Canonical source, graph and LLVM text. -/
  batch : Batch.Certified budget files ts
  /-- No missing modules or unchecked suffix. -/
  count : ts.length = rows.length
  /-- Every source row has an exact, semantically checked binary. -/
  row : ∀ {i : Nat} {t : Translation}, ts[i]? = some t → ∃ a p, rows[i]? = some a ∧ Linked budget t a p

theorem certified {files : Batch.Files} {rows : List Wire.Artifact}
    (ok : validate budget files rows = true) : ∃ ts, Certified budget files rows ts := by
  simp only [validate, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨ts, _, source, tables⟩ := ok
  have batch := Batch.correct source
  refine ⟨ts, batch, Wire.Layout.aligned_length tables, ?_⟩
  intro i t get
  obtain ⟨a, hit, row⟩ := Wire.Layout.aligned_get tables get
  obtain ⟨p, good⟩ := linked (batch.valid _ (List.mem_of_getElem? get)) row
  exact ⟨a, p, hit, good⟩

end Blood.Scalar.BIR
