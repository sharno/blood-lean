import Blood.Prove.Blocks.Between
import Blood.Prove.Blocks.Worklist

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Between
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Receive parameters in exactly the order declared by the function. -/
def inputs (g : Query) (s : Scratch) : Env params :=
  (g.count, g.offsets, g.sources, g.stop, g.target, s, ())

/-- The outer environment at each while test. -/
def outer (g : Query) (tag : UInt32) (s : Scratch) : Env marked :=
  (tag, inputs g s)

/-- The two extra locals persist until the inner scan completes. -/
def inner (g : Query) (tag : UInt32) (cur top : Nat) (s : Scratch) : Env popped :=
  (cur, top, outer g tag s)

variable (ops : Ops) (budget : Nat) (g : Query) (tag : UInt32) (s : Scratch) (i : Nat)

/-- Both lexical scopes implement one and the same update on scratch.
In particular neither the index nor the two pop locals are mutated. -/
theorem entry_steps (cur top : Nat) :
    ((seedStep.run ops budget (i, outer g tag s)).map Prod.snd =
      (g.entry tag s i).map (outer g tag)) ∧
    ((exploreStep.run ops budget (i, inner g tag cur top s)).map Prod.snd =
      (g.entry tag s i).map (inner g tag cur top)) := by
  constructor <;>
    dsimp [seedStep, exploreStep, Effect.run, Term.eval, localRef, read, resolve, Ref.get, Ref.set,
      Option.get, inner, outer, inputs, Field.read, Field.write, Test.eval, Option.bind_eq_bind,
      Option.bind_some]
  all_goals
    cases fetch : g.sources[i]? with
    | none => simp [Query.entry, Query.predAt, fetch]
    | some p =>
      simp only [Query.entry, Query.predAt, fetch, Option.map_some, Option.bind_eq_bind,
        Option.bind_some]
      cases h : g.stop with
      | none =>
        simp [Query.visit, h, Scratch.discover, Option.bind_assoc, Function.comp_def]
        congr 1
        funext
        split <;> simp [Option.bind_assoc, Function.comp_def, inner, outer, inputs, h]
        rfl
      | some stop =>
        by_cases eq : p.toNat = stop
        · simp [Query.visit, h, inner, outer, inputs, eq]
        · simp [Query.visit, h, Scratch.discover, Option.bind_assoc, Function.comp_def,
            eq, Ne.symm eq]
          congr 1
          funext
          split <;> simp [Option.bind_assoc, Function.comp_def, inner, outer, inputs, h]
          rfl

/-- A list fold lifts through any embedding that commutes with a
single partial step. A failed lookup on one side fails on the other. -/
theorem fold_lift {α β : Type} (embed : α → β)
    (left : α → Nat → Option α) (right : β → Nat → Option β)
    (step : ∀ x i, right (embed x) i = (left x i).map embed) (xs : List Nat) (a : α) :
    xs.foldlM right (embed a) = (xs.foldlM left a).map embed := by
  induction xs generalizing a with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldlM_cons, List.foldlM_cons, step]
    cases left a i with
    | none => rfl
    | some a' => exact ih a'

/-- Lift a whole pre-test loop, preserving both failure and the count
of successful iterations. -/
theorem loop_lift {α β : Type} (embed : α → β)
    (test : α → Option Bool) (check : β → Option Bool)
    (left : α → Option α) (right : β → Option β)
    (same : ∀ x, check (embed x) = test x)
    (step : ∀ x, right (embed x) = (left x).map embed) (fuel : Nat) (a : α) :
    iterateWhile check right fuel (embed a) = (iterateWhile test left fuel a).map embed := by
  induction fuel generalizing a with
  | zero =>
    rw [iterateWhile, same, iterateWhile]
    cases test a with
    | none => rfl
    | some ok => cases ok <;> rfl
  | succ n ih =>
    rw [iterateWhile, same, iterateWhile]
    cases test a with
    | none => rfl
    | some ok =>
      cases ok with
      | false => rfl
      | true =>
        simp only [Option.bind_eq_bind, Option.bind_some, ↓reduceIte, step]
        cases left a with
        | none => rfl
        | some x => exact ih x

/-- Execute one range scan at either lexical depth. -/
theorem scan_lift {Γ : Context} (embed : Scratch → Env Γ)
    (body : Effect (("pi", .size) :: Γ))
    (step : ∀ s i, (body.run ops budget (i, embed s)).map Prod.snd =
      (g.entry tag s i).map embed) (v : Nat) :
    (do
      let low ← g.offsets[v]?
      guard (v + 1 < 2^64)
      let high ← g.offsets[v+1]?
      runRange (n := "pi") low.toNat high.toNat (body.run ops budget) (embed s)) =
      (g.scan tag v s).map embed := by
  cases lo : g.offsets[v]? with
  | none => simp [Query.scan, Query.indices, lo]
  | some a =>
    by_cases fits : v + 1 < 2^64
    · cases hi : g.offsets[v+1]? with
      | none => simp [Query.scan, Query.indices, lo, hi, guard, fits]
      | some b =>
        simp only [Query.scan, Query.indices, lo, hi, guard, fits, ↓reduceIte,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def, runRange]
        exact fold_lift embed (g.entry tag)
          (fun e i => (body.run ops budget (i,e)).map Prod.snd) step _ s
    · simp [Query.scan, Query.indices, lo, guard, fits]
      rfl

theorem seed_eq :
    seed.run ops budget (outer g tag s) = (g.scan tag g.target s).map (outer g tag) := by
  have sim := scan_lift ops budget g tag s (outer g tag) seedStep
    (fun state j => (entry_steps ops budget g tag state j 0 0).1) g.target
  dsimp [seed, Effect.run, Term.eval, read, localRef, resolve, Ref.get, Option.get, outer, inputs,
    Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some] at sim ⊢
  exact sim

theorem explore_eq (cur top : Nat) :
    explore.run ops budget (inner g tag cur top s) =
      (g.scan tag cur s).map (inner g tag cur top) := by
  have sim := scan_lift ops budget g tag s (inner g tag cur top) exploreStep
    (fun state j => (entry_steps ops budget g tag state j cur top).2) cur
  dsimp [explore, Effect.run, Term.eval, read, localRef, resolve, Ref.get, Option.get, inner, outer,
    inputs, Option.bind_eq_bind, Option.bind_some]
  simp only [Option.bind_eq_bind, Option.bind_assoc, Option.bind_some] at sim ⊢
  exact sim

end Between

end Blood.Prove.Blocks
