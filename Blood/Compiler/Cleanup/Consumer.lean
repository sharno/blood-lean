import Blood.Compiler.Link

/-! A destructor in this fragment unpacks a single-field linear record.
Resolve it by the actual slot table, compare nominal identities and check
the body against the operations that implement this consumption. -/
namespace Blood.Compiler.Cleanup

/-- Local and temporary ordinals of a linear record destructor. -/
structure Unpack where
  /-- Register containing the moved record. -/
  moved : Nat
  /-- Local holding the record during destructuring. -/
  saved : Nat
  /-- Register holding the single scalar field. -/
  field : Nat
  /-- Scalar binding produced by the pattern. -/
  bound : Nat
  /-- Unit-valued result. -/
  result : Nat
deriving DecidableEq

/-- Exact operation stream for a complete one-field pattern followed by
the end of both locals. -/
def Unpack.blocks (u : Unpack) : List Block :=
  [⟨[.read u.moved ⟨slot 0, .move, .take⟩, .fill (slot u.saved) u.moved,
      .read u.field ⟨⟨.local u.saved, [.field 0]⟩, .value, .copy⟩,
      .fill (slot u.bound) u.field], .jump 1⟩,
   ⟨[.pure u.result (.bits 0) [] .checked, .scopeEnd [u.saved, u.bound]], .ret u.result⟩]

/-- Recover the candidate local numbers. The entire stream is compared
against the canonical expansion before its effects are used. -/
def unpack (b : Body) : Option Unpack := do
  let [⟨[.read first _, .fill ⟨.local saved, _⟩ _, .read field _, .fill ⟨.local bound, _⟩ _],
    _⟩, ⟨_, .ret result⟩] := b.blocks | none
  return ⟨first, saved, field, bound, result⟩

/-- The sole linear input is fully destructured and only unit can return. -/
def consumer (p : ResourceProc) : Bool :=
  let d := p.decl
  let b := d.body
  p.fields == [.int false 64] && b.typed && b.errors.isEmpty &&
  b.binders == [.move] && d.typeAt (slot 0) == some (.nominal p.record) &&
  b.types[b.result]? == some .unit && b.entry == 0 &&
  (unpack b).any fun u =>
    decide ([0, u.saved, u.bound].Nodup ∧ [u.moved, u.field, u.result].Nodup) &&
    d.typeAt (slot u.bound) == some .word && b.blocks == u.blocks

/-- A call to the resolved destructor must take an owned input and
return unit. Compare the callee's contract in full. -/
def consumes (program : List ResourceProc) (caller : ResourceProc)
    (dst : Nat) (call : Call) (src : Nat) : Bool :=
  let d := caller.decl
  d.typeAt (temp src) == some (.nominal caller.record) && d.typeAt (temp dst) == some .unit &&
  call.args == [.temp src] && call.modes == [.move] &&
  (d.slots[call.target]?).any fun row =>
    match program.filter (·.decl.row == row) with
    | [callee] =>
      callee.record == caller.record && callee.fields == caller.fields && consumer callee &&
      call.contract == callee.decl.body.contract
    | [] | _ :: _ :: _ => false

/-- The identity is initially owned by the move parameter and ends its
lifetime only when its single field has been bound and both locals end. -/
inductive Phase where
  /-- The incoming record has one owner. -/
  | owned (place : Root)
  /-- Its single field has been extracted, awaiting the local binding. -/
  | field (record : Nat) (reg : Nat)
  /-- The record is decomposed into an ordinary unrestricted binding. -/
  | bound (record scalar : Nat)
  /-- No right to consume the input remains. -/
  | spent
deriving DecidableEq

/-- Follow the actual operands. A move from any place other than the
current owner, an extra extraction or a second consumption is stuck. -/
def transfer : Phase → Op → Option Phase
  | .owned r, .read dst ⟨⟨src, []⟩, .move, .take⟩ =>
    if src = r then some (.owned (.temp dst)) else none
  | .owned (.temp t), .fill ⟨.local i, []⟩ src =>
    if src = t then some (.owned (.local i)) else none
  | .owned (.local i), .read dst ⟨⟨.local src, [.field 0]⟩, .value, .copy⟩ =>
    if src = i then some (.field i dst) else none
  | .field i t, .fill ⟨.local j, []⟩ src =>
    if src = t then some (.bound i j) else none
  | .bound i j, .pure _ (.bits 0) [] .checked => some (.bound i j)
  | .bound i j, .scopeEnd ids =>
    if ids = [i, j] then some .spent else none
  | .owned _, _ | .field .., _ | .bound .., _ | .spent, _ => none

/-- Replaying the checked callee consumes its only resource. -/
theorem consumed {p : ResourceProc} (ok : consumer p = true) :
    p.decl.body.binders = [.move] ∧ p.fields = [.int false 64] ∧
      ∃ u : Unpack, p.decl.body.blocks = u.blocks ∧
        (p.decl.body.blocks.flatMap Block.ops).foldlM transfer (.owned (.local 0)) =
          some .spent := by
  simp only [consumer, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨fields, _⟩, _⟩, binder⟩, _⟩, _⟩, _⟩, u, _, _, code⟩ := ok
  refine ⟨binder, fields, u, code, ?_⟩
  rw [code]
  simp [Unpack.blocks, slot, List.foldlM_cons, transfer]

/-- Each accepted call has a concrete resolved non-failing destructor. -/
theorem destination {program : List ResourceProc} {caller : ResourceProc}
    {dst src : Nat} {call : Call} (ok : consumes program caller dst call src = true) :
    ∃ d ∈ program, caller.decl.slots[call.target]? = some d.decl.row ∧
      d.record = caller.record ∧ consumer d = true ∧ call.contract = d.decl.body.contract := by
  simp only [consumes, Option.any_eq_true, Bool.and_eq_true] at ok
  obtain ⟨_, row, slotEq, guard⟩ := ok
  split at guard <;> try contradiction
  rename_i d unique
  have mem : d ∈ program.filter (·.decl.row == row) := by simp [unique]
  obtain ⟨inside, eq⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true, beq_iff_eq] at guard
  exact ⟨d, inside, by rwa [eq_of_beq eq], guard.1.1.1, guard.1.2, guard.2⟩

end Blood.Compiler.Cleanup
