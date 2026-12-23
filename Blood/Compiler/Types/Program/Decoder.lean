import Blood.Compiler.Types.Program.Step
import Blood.Compiler.Types.Program.Access
import Blood.Compiler.Types.Program.Binders

namespace Blood.Compiler.Types.Program
open Walk

/-- The two entry points required for recursive comparisons. A missing
result here means the source interpreter failed, never a type mismatch. -/
structure Decoder where
  /-- Which sub-comparisons the caller owes. -/
  step : List Ty → Nat → List Ty → Nat → Rule → Option Answer
  /-- One indexed child of a group. -/
  kid : List Ty → Nat → Nat → Option Nat

/-- A correct decoder is total even on non-canonical or malformed tables. -/
structure Decoder.Exact (d : Decoder) : Prop where
  /-- The full comparison including the two bounds guards. -/
  step : ∀ a x b y r, d.step a x b y r = some (Types.step a x b y r)
  /-- The sentinel is a value of the interpreted function. -/
  kid : ∀ a x i, d.kid a x i = some (Ty.kid a x i)

namespace Decoder
variable {d : Decoder} {δ : Type} [DecidableEq δ]

/-- Follow every requested position, failing evaluation on a failed call. -/
def pairs (f : Decoder) (a : List Ty) (x : Nat) (b : List Ty) (y : Nat) (is : List Nat) :
    Option (List Pair) :=
  is.mapM fun i => do return (← f.kid a x i, ← f.kid b y i)

theorem pairs_exact (ok : d.Exact) (a : List Ty) (x : Nat) (b : List Ty) (y : Nat) (is : List Nat) :
    d.pairs a x b y is = some (is.map fun i => (Ty.kid a x i, Ty.kid b y i)) := by
  unfold pairs
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.mapM_cons, ih, ok.kid, ok.kid]
    rfl

/-- Resolve both slot paths in the caller before taking children of
a named type. A rejected comparison returns `some none`. -/
def expand (f : Decoder) (a : Arena δ) (x : Nat) (b : Arena δ) (y : Nat) :
    Option (Option (List Pair)) := do
  let pairs := fun n => f.pairs a.nodes x b.nodes y (List.range n)
  match ← f.step a.nodes x b.nodes y .exact with
  | .differ => return none
  | .same => return some []
  | .kid i j _ => return some [(i, j)]
  | .kids n => return some (← pairs n)
  | .nominal n =>
    let p ← a.nodes[x]?
    let q ← b.nodes[y]?
    if p.layer.label a.name = q.layer.label b.name then return some (← pairs n)
    else return none

theorem expand_exact (ok : d.Exact) (a : Arena δ) (x : Nat) (b : Arena δ) (y : Nat) :
    d.expand a x b y = some (Types.expand a.name a.nodes x b.name b.nodes y) := by
  simp only [expand, Types.expand, ok.step, pairs_exact ok, Option.bind_eq_bind, Option.bind_some]
  cases left : a.nodes[x]? with
  | none => simp [Types.step, left]
  | some p =>
    cases right : b.nodes[y]? with
    | none => simp [Types.step, left, right]
    | some q =>
      cases Types.step a.nodes x b.nodes y .exact <;> simp
      split <;> rfl

/-- Run the work list with calls to the interpreter. The outer option
tracks failure to interpret a call, the inner option tracks budget. -/
def run (f : Decoder) (a : Arena δ) (order : Order) :
    Nat → Nat → List Pair → List Pair → Option (Option Bool)
  | _, _, _, [] => some (some true)
  | 0, _, _, _ :: _ => some none
  | n + 1, warm, seen, (x, y) :: rest => do
    if x = y ∨ key x y ∈ seen then f.run a order n warm seen rest
    else match ← f.expand a x a y with
      | none => return some false
      | some kids => f.run a order n (warm - 1) (record warm seen x y) (order.add rest kids)

theorem run_exact (ok : d.Exact) (a : Arena δ) (o : Order) (n w : Nat) (seen work : List Pair) :
    d.run a o n w seen work = some (Walk.run a o n w seen work) := by
  induction n generalizing w seen work with
  | zero => cases work <;> rfl
  | succ n ih =>
    cases work with
    | nil => rfl
    | cons p rest =>
      obtain ⟨x, y⟩ := p
      rw [run, Walk.run]
      split
      · exact ih ..
      · rw [expand_exact ok]
        simp only [Option.bind_eq_bind, Option.bind_some]
        cases Types.expand a.name a.nodes x a.name a.nodes y
        · rfl
        · exact ih ..

/-- The traversal with the table-derived budget. -/
def check (f : Decoder) (a : Arena δ) (o : Order) (x y : Nat) (w : Nat := 16) :
    Option (Option Bool) :=
  f.run a o (budget a.nodes w) w [] [(x, y)]

theorem check_exact (ok : d.Exact) (a : Arena δ) (o : Order) (x y w : Nat) :
    d.check a o x y w = some (Walk.check a o x y w) :=
  run_exact ok ..

end Decoder
end Blood.Compiler.Types.Program
