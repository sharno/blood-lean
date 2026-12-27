import Blood.Compiler.BIR.Ownership.Finish

namespace Blood.Compiler.BIR.Ownership.Tests
open Compiler.Ownership (Duties Discharged)

/-- Expected payload and the original owners now occupying selected
mutable parameters. The separate schedule fixes the consumption order. -/
structure Outcome where
  /-- Ownership contents of the raw return register. -/
  payload : Cell Place
  /-- Input and current token identity for each asserted slot. -/
  owners : List (Place × Place)

/-- Compare the physical payload and each independently specified owner. -/
def Outcome.matches (expect : Outcome) (out : Position) (r : Wire.Id .reg) : Bool :=
  Store.fetch (temp r.index) out.state.store == some expect.payload &&
  expect.owners.all fun (i, owner) => out.state.store.lookup i == some (.owner owner)

/-- Positive witnesses for each supported control-flow shape. -/
inductive Routes where
  /-- No edges needed. -/
  | straight (result : Outcome)
  /-- The two successors join at block four. -/
  | branch (yes no : Outcome)
  /-- Exit immediately and after two decrements. -/
  | loop (result : Outcome)

/-- The compiler emits a direct then arm and a two-edge else arm. -/
def Routes.cases : Routes → List (List Nat × Outcome)
  | .straight result => [([], result)]
  | .branch yes no => [([2, 4], yes), ([3, 1, 4], no)]
  | .loop result => [([1, 4, 2, 5], result), ([1, 3, 1, 3, 1, 4, 2, 5], result)]

private def held (i : Nat) : Outcome := ⟨.loan (.held (slot i)), []⟩

private def direct (i : Nat) : Outcome := ⟨.loan (.storage (slot i)), [(slot i, slot i)]⟩

private def element (i : Nat) : Outcome := ⟨.loan (.held ⟨.local 0, [.index i]⟩), []⟩

private def swapped : Outcome := ⟨.owner (slot 0), [(slot 0, slot 1)]⟩

private def first : Place := ⟨.local 0, [.field 0]⟩
private def second : Place := ⟨.local 0, [.field 1]⟩
private def nameView : Outcome := ⟨.loan (.storage first), [(first, first)]⟩

/-- The expected lender, outgoing owner and cleanup obligations come
from reading the source examples independently of the BIR. -/
def contracts : List (String × Duties × Routes) :=
  [("identity", .transfer, .straight (held 0)),
    ("passStr", .transfer, .straight ⟨.owner (slot 0), []⟩),
    ("expose", .transfer, .straight (direct 0)),
    ("exclusive", .transfer, .straight (direct 0)),
    ("whichever", .transfer, .branch (held 0) (held 1)),
    ("branchView", .transfer, .branch (direct 0) (direct 1)),
    ("sliceLoan", .transfer, .straight (element 0)),
    ("strSwap", .transfer, .straight swapped),
    ("strSwapWhen", .transfer, .branch swapped ⟨.owner (slot 1), [(slot 0, slot 0)]⟩),
    ("editAndLend", .scheduled { direct := [slot 0] },
      .straight ⟨.loan (.storage (slot 0)), [(slot 0, slot 1)]⟩),
    ("borrowAndWrite", .scheduled { direct := [slot 1] },
      .straight ⟨.loan (.storage (slot 0)), [(slot 0, slot 0), (slot 1, slot 2)]⟩),
    ("discard", .scheduled { direct := [slot 0] }, .straight ⟨.bits, []⟩),
    ("reorder", .transfer, .straight ⟨.loan (.storage (slot 0)), [(slot 0, slot 1), (slot 1, slot 0)]⟩),
    ("twoElements", .transfer, .branch (element 1) (element 4)),
    ("linearId", .transfer, .straight ⟨.owner (slot 0), []⟩),
    ("peek", .transfer, .straight ⟨.bits, []⟩),
    ("swapTicket", .transfer, .straight swapped),
    ("gate", .transfer, .branch swapped ⟨.owner (slot 1), [(slot 0, slot 0)]⟩),
    ("score", .transfer, .straight ⟨.bits, []⟩),
    ("gameName", .transfer, .straight nameView),
    ("nameScore", .transfer, .straight nameView),
    ("scoreWhile", .transfer, .loop nameView),
    ("swapPair", .transfer,
      .straight ⟨.loan (.storage first), [(first, second), (second, first)]⟩),
    ("writePair", .scheduled { direct := [second] },
      .straight ⟨.loan (.storage first), [(first, first), (second, slot 1)]⟩),
    ("bundle", .transfer, .straight
      ⟨.package (.record 3 [2, 2]) [.held (slot 1), .held (slot 0)], []⟩),
    ("copies", .transfer, .straight
      ⟨.package (.record 3 [2, 2]) [.held (slot 0), .held (slot 0)], []⟩),
    ("captured", .transfer, .straight
      ⟨.package (.record 3 [2, 2]) [.storage (slot 0), .held (slot 1)], [(slot 0, slot 0)]⟩),
    ("sides", .transfer, .straight
      ⟨.package (.record 2 [3, 3]) [.storage (slot 1), .storage (slot 0)],
        [(slot 0, slot 0), (slot 1, slot 1)]⟩),
    ("chooseBundle", .transfer, .branch
      ⟨.package (.record 4 [2, 2]) [.held (slot 1), .held (slot 0)], []⟩
      ⟨.package (.record 4 [2, 2]) [.held (slot 0), .held (slot 1)], []⟩),
    ("packChoice", .transfer, .branch
      ⟨.package (.record 4 [2, 2]) [.held (slot 1), .held (slot 0)], []⟩
      ⟨.package (.record 4 [2, 2]) [.held (slot 0), .held (slot 0)], []⟩),
    ("nestedView", .transfer, .straight ⟨.loan (.held first), []⟩),
    ("mixRecord", .transfer, .straight
      ⟨.package (.record 4 [3, 3]) [.held (slot 1), .storage first], [(first, first)]⟩),
    ("packIndex", .transfer, .straight
      ⟨.package (.record 5 [2, 2]) [.held ⟨.local 0, [.index 0]⟩, .held ⟨.local 0, [.index 2]⟩], []⟩),
    ("packedTrio", .transfer, .straight
      ⟨.package (.record 3 [2, 2, 2]) [.held (slot 1), .held (slot 2), .held (slot 0)], []⟩)]

/-- Each listed result must be witnessed by an actual return. -/
def Routes.realized (paths : Routes) (p : Program) : Bool :=
  paths.cases.all fun (route, want) =>
    (finish p route).any fun (out, r) => want.matches out r

/-- A positive observation and the full discharge judgment for that path. -/
def Witnesses {bytes : Wire.Bytes} {graph : Body} {duty : Duties}
    (v : Linked bytes graph duty) (paths : Routes) : Prop :=
  ∀ ⦃route want⦄, (route, want) ∈ paths.cases →
    ∃ out r, finish v.program route = some (out, r) ∧ Returns v.program out r ∧
      want.matches out r = true ∧ Discharged v.program.subject duty (.ret r.index) r.index
        .success out.state

theorem witnessed {bytes : Wire.Bytes} {graph : Body} {duty : Duties}
    {v : Linked bytes graph duty} {paths : Routes} (ok : paths.realized v.program = true) :
    Witnesses v paths := by
  intro route want mem
  simp only [Routes.realized, List.all_eq_true, Option.any_eq_true] at ok
  obtain ⟨⟨out, r⟩, ran, correct⟩ := ok _ mem
  exact ⟨out, r, ran, finished.mp ⟨route, ran⟩, correct, v.replay_return ran⟩

end Blood.Compiler.BIR.Ownership.Tests
