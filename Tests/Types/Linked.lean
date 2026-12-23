import Tests.Types.Source
import Blood.Compiler.Types.Program.Decoder

namespace Blood.Compiler.Types.Tests
open Surface.Tests
open Prove.Source.Typed (Function)
open Program (meaning empty)
open Walk

/-- Dependencies are each checked against their declarations before use. -/
def support : Program.Imports := { empty with
  absent := Program.absent.checked (excerpt rawstep 2 2) (meaning empty) ()
  binders := fun ps qs =>
    Program.binders.checked (excerpt rawstep 20 24) (meaning empty) (ps, qs, ())
  leaf := fun p => Program.leaf.checked (excerpt rawstep 28 30) (meaning empty) (p, ()) }

theorem support_absent : support.absent = some Ty.absent := by
  dsimp only [support]
  rw [Function.checked_eq (fn := Program.absent) absent_source]
  exact Program.absent_exact _

theorem support_ready : Program.Ready support := by
  constructor
  · intro ps qs
    dsimp only [support]
    rw [Function.checked_eq (fn := Program.binders) binders_source]
    exact Program.binders_exact ..
  · intro p
    dsimp only [support]
    rw [Function.checked_eq (fn := Program.leaf) leaf_source]
    exact Program.leaf_exact ..

/-- Both callers evaluate the same checked library. -/
def decoder : Program.Decoder where
  step := fun a x b y r =>
    Program.compare.checked (excerpt rawstep 41 67) (meaning support) (a, x, b, y, r, ())
  kid := fun a x i =>
    Program.kid.checked (excerpt rawstep 7 17) (meaning support) (a, x, i, ())

theorem decoder_exact : decoder.Exact := by
  constructor
  · intro a x b y r
    dsimp only [decoder]
    rw [Function.checked_eq (fn := Program.compare) compare_source]
    exact Program.step_exact support_ready ..
  · intro a x i
    dsimp only [decoder]
    rw [Function.checked_eq (fn := Program.kid) kid_source]
    exact Program.kid_exact support_absent ..

/-- Resolve the comparison policy through both functions in infer.blood. -/
def policy (b : Binder) : Option Rule := do
  let r ← Program.fromBinder.checked (excerpt rawrel 11 16) (meaning empty) (b, ())
  Program.viewRule.checked (excerpt rawrel 3 9) (meaning empty) (r, ())

theorem policy_exact (b : Binder) : policy b = some (Rel.ofBinder b).rule := by
  rw [policy, Function.checked_eq (fn := Program.fromBinder) fromBinder_source,
    Program.rel_exact]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Function.checked_eq (fn := Program.viewRule) viewRule_source]
  exact Program.rule_exact ..

/-- Calling convention and view policy agree at the source level. -/
theorem parameters (b : Binder) :
    (Program.convention.checked (excerpt rawbuiltin 4 10) (meaning empty) (b, ()),
      policy b) = match b with
    | .view => (some Convention.read, some Rule.collapse)
    | .mut => (some .inout, some .distinct)
    | .move => (some .move, some .distinct) := by
  rw [Function.checked_eq (fn := Program.convention) convention_source,
    Program.convention_exact, policy_exact]
  cases b <;> rfl

variable {δ : Type} [DecidableEq δ] {a : Arena δ} {x y : Nat}

/-- A source-checked expansion remains exact across different slot spaces. -/
theorem expansion (b : Arena δ) (ps : List Pair) :
    decoder.expand a x b y = some (some ps) ↔
    ∃ p q : Ty, a.nodes[x]? = some p ∧ b.nodes[y]? = some q ∧ p.layer.resolved = true ∧
      p.layer.label a.name = q.layer.label b.name ∧ p.children.length = q.children.length ∧
      p.children.zip q.children = ps := by
  rw [Program.Decoder.expand_exact decoder_exact, Option.some.injEq]
  exact expand_iff ..

/-- Every step in either work list calls the interpreted declarations.
The result coincides with the optimized two-vector algorithm. -/
theorem source_physical (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) (o : Order) :
    decoder.check a o x y = some (physical a o x y) := by
  rw [Program.Decoder.check_exact decoder_exact, physical_eq valid small left right]

/-- Agreement and disagreement are both complete. Every admitted input
finishes, including those with cycles or shared subgraphs. -/
theorem source_decision (valid : Closed a.nodes)
    (left : x < a.nodes.length) (right : y < a.nodes.length) (o : Order) (w : Nat) :
    (decoder.check a o x y w = some (some true) ↔ a.Same x a y) ∧
    (decoder.check a o x y w = some (some false) ↔ ∃ path, a.observe x path ≠ a.observe y path) ∧
    (∃ answer, decoder.check a o x y w = some (some answer)) := by
  rw [Program.Decoder.check_exact decoder_exact]
  simp only [Option.some.injEq]
  exact ⟨exact_iff valid left right, different_iff valid left right,
    Option.ne_none_iff_exists'.mp (total a o x y w)⟩

/-- Checked binder policies call the root comparator with the right rule. -/
theorem source_policy (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) (b : Binder) :
    Decides ((policy b).bind (compareRoots a x y)) (Related a x y (Rel.ofBinder b).rule) := by
  rw [policy_exact, Option.bind_some]
  exact compare_correct valid small left right _

end Blood.Compiler.Types.Tests
