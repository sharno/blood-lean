import Blood.Compiler.Own.Ledger

/-! Cursor semantics for the loop in own_path_finish_euler. The outer
iterator is the unconsumed suffix of top_roots. Each push on the two
inner stacks creates one frame, so a pop returns both the id and its
cursor, or never occurs. The machine does not inspect the logical forest. -/
namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- Immutable columns of a path table at numbering time. -/
structure Cell where
  /-- Key read by the two queries. -/
  addr : Address
  /-- Immediate children in insertion order. -/
  children : List Id
deriving DecidableEq

/-- Both vectors are indexed by the same dense id. -/
abbrev Table := List Cell

/-- Does each node have the stated key and children at the stated index?
Extra unrelated entries are permitted during recursive calls. -/
def Forest.embeds (table : Table) : Forest → Bool
  | .nil => true
  | .cons n sub rest =>
    table[n.id.index]? == some ⟨n.addr, sub.roots⟩ && sub.embeds table && rest.embeds table

theorem Forest.embeds_cons {d : Table} {n : Node} {sub rest : Forest} :
    (cons n sub rest).embeds d = true ↔ d[n.id.index]? = some ⟨n.addr, sub.roots⟩ ∧
      sub.embeds d = true ∧ rest.embeds d = true := by
  simp [embeds, and_assoc]

/-- Unconsumed top roots and paired id/index stacks, newest frame first. -/
inductive Work where
  /-- No open vertices. -/
  | roots (remaining : List Id)
  /-- An active vertex, its next child, and all suspended frames. -/
  | frame (parent : Id) (cursor : Nat) (outer : Work)
deriving DecidableEq, Repr

/-- Result of inspecting the current cursor. -/
inductive Action where
  /-- The stacks are empty and all roots have been processed. -/
  | done
  /-- Discover a root or child. -/
  | enter (id : Id) (resumeAt : Work)
  /-- Finish processing a node. -/
  | leave (id : Id) (resumeAt : Work)
deriving DecidableEq, Repr

namespace Work

/-- Advance only the active cursor. -/
def advance : Work → Nat → Work
  | .roots rs, n => .roots (rs.drop n)
  | .frame id k outer, n => .frame id (k + n) outer

theorem zero (w : Work) : w.advance 0 = w := by cases w <;> simp [advance]

theorem add (w : Work) (k j : Nat) : (w.advance k).advance j = w.advance (k + j) := by
  cases w <;> simp [advance, Nat.add_assoc]

/-- List of IDs yet to be processed at this level. The actual step uses
one indexed read, with no suffix allocation. -/
def pending (d : Table) : Work → Option (List Id)
  | .roots rs => some rs
  | .frame id k _ => (d[id.index]?).map fun cell => cell.children.drop k

/-- Inspect one root, or run the index test on the top of the stack.
The outer Option fails only for an invalid table read. -/
def inspect (d : Table) : Work → Option Action
  | .roots [] => some .done
  | .roots (r :: rs) => some (.enter r (.roots rs))
  | .frame id k outer => do
    let cell ← d[id.index]?
    match cell.children[k]? with
    | some child => return .enter child (.frame id (k + 1) outer)
    | none => return .leave id outer

theorem ready {d : Table} {w : Work} {i : Id} {is : List Id}
    (pendingIds : w.pending d = some (i :: is)) :
    w.inspect d = some (.enter i (w.advance 1)) ∧ (w.advance 1).pending d = some is := by
  cases w with
  | roots rs =>
    have h : rs = i :: is := Option.some.inj pendingIds
    subst rs
    exact ⟨rfl, rfl⟩
  | frame id k outer =>
    simp only [pending, Option.map_eq_some_iff] at pendingIds
    obtain ⟨cell, read, rest⟩ := pendingIds
    have head : cell.children[k]? = some i := by rw [← List.head?_drop, rest]; rfl
    have tail : cell.children.drop (k + 1) = is := by rw [← List.drop_drop, rest]; rfl
    simp [advance, inspect, read, head, pending, tail]

theorem finished {d : Table} {id : Id} {cell : Cell} (read : d[id.index]? = some cell)
    (w : Work) :
    ((frame id 0 w).advance cell.children.length).inspect d = some (.leave id w) := by
  simp [advance, inspect, read]

end Work

end Blood.Compiler.Own
