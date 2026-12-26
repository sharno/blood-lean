import Blood.Compiler.Infer.Unify.Model

namespace Blood.Compiler.Infer.Unify
open Types (Rel)
open Types.Floyd (point)
open Types.Views (link)

/-- Repeatedly dereference only outer views. After the first missing edge
the point stays fixed, including when that point is beyond the table. -/
def strip (nodes : List Ty) (id : TypeId) : Rel → TypeId
  | .read => ⟨point (link nodes) id.index nodes.length⟩
  | .write | .exact => id

/-- Forwarded and empty paths are rejected before the environment is read.
The oracle supplies the signature walk of a nonempty direct path. -/
def rowAt (sigs : Signatures) (p : Types.Path) : Option Nat :=
  if p.forwarded || p.slots.isEmpty then none else sigs p

/-- Unresolved paths can still compare by their complete spelling. They
are in a separate summand so no missing path aliases a resolved row. -/
def name (sigs : Signatures) (p : Types.Path) : Types.Path ⊕ Nat :=
  match rowAt sigs p with
  | none => .inl p
  | some i => .inr i

/-- Same-slot paths compare their forwarding flags without a lookup.
Distinct paths agree only via one common, present signature. -/
def sameNominal (sigs : Signatures) (p q : Types.Path) : Bool :=
  if p.slots = q.slots then decide (p.forwarded = q.forwarded)
  else if p.slots.isEmpty || q.slots.isEmpty then false
  else match rowAt sigs p, rowAt sigs q with
    | some a, some b => decide (a = b)
    | none, _ | _, none => false

theorem sameNominal_iff (sigs : Signatures) (p q : Types.Path) :
    sameNominal sigs p q = true ↔ name sigs p = name sigs q := by
  by_cases eq : p.slots = q.slots
  · obtain ⟨xs, f⟩ := p
    obtain ⟨ys, g⟩ := q
    change xs = ys at eq
    subst ys
    cases f <;> cases g <;> simp [sameNominal, name, rowAt] <;>
      split <;> simp
  · have ne : p ≠ q := fun h => eq (congrArg Types.Path.slots h)
    simp only [sameNominal, eq, ↓reduceIte, name]
    by_cases empty : (p.slots.isEmpty || q.slots.isEmpty) = true
    · rw [ite_eq_left empty]
      rcases Bool.or_eq_true_iff.mp empty with h | h
      · rw [show rowAt sigs p = none by simp [rowAt, h]]
        cases rowAt sigs q <;> simp [ne]
      · rw [show rowAt sigs q = none by simp [rowAt, h]]
        cases rowAt sigs p <;> simp [ne]
    · rw [ite_eq_right empty]
      cases rowAt sigs p <;> cases rowAt sigs q <;> simp [ne]

/-- The cache can only be used after its inline allowance has been
consumed. A successful child later discharges the outstanding insertion. -/
inductive Visit where
  /-- A previously completed pair has already solved this obligation. -/
  | hit
  /-- Descend without performing a lookup or an insertion. -/
  | direct (next : Memo)
  /-- Insert only after every child has succeeded. -/
  | record

/-- The allowance counts comparisons across the whole walk. -/
def Memo.spend (m : Memo) : Bool × Memo :=
  match m.remaining with
  | 0 => (true, m)
  | n+1 => (false, { m with remaining := n })

/-- Read and write visits neither consume nor consult exact facts. -/
def Memo.visit (m : Memo) (p : Pair) (rel : Rel) : Visit :=
  match rel with
  | .read | .write => .direct m
  | .exact =>
    match m.spend with
    | (false, next) => .direct next
    | (true, _) => if p ∈ m.solved then .hit else .record

/-- A completed exact comparison contributes one fact. -/
def Memo.remember (m : Memo) (p : Pair) : Memo :=
  { m with solved := m.solved.insert p }

theorem Memo.hit_iff (m : Memo) (p : Pair) (r : Rel) :
    m.visit p r = .hit ↔ r = .exact ∧ m.remaining = 0 ∧ p ∈ m.solved := by
  cases r <;> cases left : m.remaining <;> simp [visit, spend, left]

/-- Each child has its own pair of interned type IDs. -/
def children (a b : Ty) : List Pair :=
  List.zipWith (fun i j => ⟨⟨i⟩, ⟨j⟩⟩) a.children b.children

/-- Label equality checks binder order, variant, array and SIMD dimensions,
and closure failure propagation. Arity must agree before zipping. -/
def decompose (sigs : Signatures) (a b : Ty) : Option (List Pair) :=
  if a.layer.label (name sigs) = b.layer.label (name sigs) ∧ a.children.length = b.children.length
  then some (children a b) else none

theorem decompose_iff {sigs : Signatures} {a b : Ty} {xs : List Pair} :
    decompose sigs a b = some xs ↔
      a.layer.label (name sigs) = b.layer.label (name sigs) ∧
      a.children.length = b.children.length ∧ children a b = xs := by
  simp [decompose, and_assoc]

/-- Instantiate the same caller tables at a new pair of IDs. -/
def Goal.atPair (g : Goal) (p : Pair) (rel : Rel) : Goal :=
  { g with left := p.left, right := p.right, rel }

/-- The cache always indexes the current heads in order. -/
def Goal.pair (g : Goal) : Pair := ⟨g.left, g.right⟩

end Blood.Compiler.Infer.Unify
