import Blood.Compiler.Types.Observe

/-! Work lists for exact type comparison in one arena. Pairs are in
processing order. The checker's left and right stacks have their tops at
the front. For emission, the lists start at the cursor in both queues. -/
namespace Blood.Compiler.Types.Walk
open Arena

/-- A pair of row IDs in the same table. -/
abbrev Pair := Nat × Nat

/-- Which end gets the newly contributed children. -/
inductive Order where
  /-- The checker pops from the end after pushing children in reverse order. -/
  | stack
  /-- The emitter appends children in their original order. -/
  | queue
deriving DecidableEq

/-- Insert a group of child pairs into the remaining obligations. -/
def Order.add (order : Order) (rest children : List Pair) : List Pair :=
  match order with
  | .stack => children ++ rest
  | .queue => rest ++ children

theorem Order.mem_add {rest children : List Pair} {p : Pair} (order : Order) :
    p ∈ order.add rest children ↔ p ∈ rest ∨ p ∈ children := by
  cases order <;> simp [add, or_comm]

theorem Order.length_add (order : Order) (rest children : List Pair) :
    (order.add rest children).length = rest.length + children.length := by
  cases order <;> simp [add, Nat.add_comm]

/-- The high half of the comparison key always holds the smaller ID. -/
def key (x y : Nat) : Pair := (min x y, max x y)

theorem key_eq {x y u v : Nat} :
    key x y = key u v ↔ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  simp only [key, Prod.mk.injEq]
  omega

/-- Blood leaves the first `warm` expansions out of the set. -/
def record (warm : Nat) (seen : List Pair) (x y : Nat) : List Pair :=
  if warm = 0 then key x y :: seen else seen

variable {δ : Type} [DecidableEq δ]

/-- Only exhaustion of the external budget returns `none`. A disagreeing
head returns `some false`. An identical pair consumes no comparison step. -/
def run (a : Arena δ) (order : Order) : Nat → Nat → List Pair → List Pair → Option Bool
  | _, _, _, [] => some true
  | 0, _, _, _ :: _ => none
  | n + 1, warm, seen, (x, y) :: rest =>
    if x = y ∨ key x y ∈ seen then run a order n warm seen rest
    else
      match expand a.name a.nodes x a.name a.nodes y with
      | none => some false
      | some kids => run a order n (warm - 1) (record warm seen x y) (order.add rest kids)

/-- Sufficient budget derived from the number of ordered pairs and
the total number of child references in the table. -/
def budget (table : List Ty) (warm : Nat) : Nat :=
  1 + (warm + table.length * table.length) * (table.flatMap Ty.children).length

/-- Compare one pair, with a configurable inline prefix. -/
def check (a : Arena δ) (order : Order) (x y : Nat) (warm : Nat := 16) : Option Bool :=
  run a order (budget a.nodes warm) warm [] [(x, y)]

/-- Pointwise truth of all outstanding or remembered pairs. -/
def Every (R : Nat → Nat → Prop) (ps : List Pair) : Prop :=
  ∀ u v, (u, v) ∈ ps → R u v

theorem every_cons {R : Nat → Nat → Prop} {x y : Nat} {ps : List Pair} :
    Every R ((x, y) :: ps) ↔ R x y ∧ Every R ps := by
  constructor
  · intro h
    exact ⟨h x y (.head _), fun u v mem => h u v (.tail _ mem)⟩
  · rintro ⟨head, tail⟩ u v m
    rcases List.mem_cons.mp m with eq | m
    · cases eq; exact head
    · exact tail u v m

theorem every_add {R : Nat → Nat → Prop} {o : Order} {ps kids : List Pair} :
    Every R (o.add ps kids) ↔ Every R ps ∧ Every R kids := by
  constructor
  · intro h
    exact ⟨fun u v m => h _ _ (o.mem_add.mpr (.inl m)),
      fun u v m => h _ _ (o.mem_add.mpr (.inr m))⟩
  · rintro ⟨left, right⟩ u v m
    exact (o.mem_add.mp m).elim (left u v) (right u v)

/-- All children of a successful expansion are genuine positions in the graph. -/
theorem expansion {a : Arena δ} {x y : Nat} {kids : List Pair}
    (ok : expand a.name a.nodes x a.name a.nodes y = some kids) :
    ∃ p q : Ty, a.nodes[x]? = some p ∧ a.nodes[y]? = some q ∧
      p.layer.label a.name = q.layer.label a.name ∧ p.children.length = q.children.length ∧
      p.children.zip q.children = kids := by
  obtain ⟨p, q, hp, hq, _, tail⟩ := (expand_iff ..).mp ok
  exact ⟨p, q, hp, hq, tail⟩

end Blood.Compiler.Types.Walk
