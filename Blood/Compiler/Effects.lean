import Blood.Compiler.Schema
import Blood.Memory

/-! Recheck the direct read and change summaries of exported graphs. The
projection supports fields of non-aliasing records. Reject indirect places
rather than silently dropping an effect. -/
namespace Blood.Compiler

/-- Distinguish reads from destructive accesses, including temporary takes. -/
inductive Effect where
  /-- Obtaining a value. -/
  | read
  /-- Overwriting or moving a value. -/
  | change
deriving DecidableEq

/-- A syntactic access before substitution at a call. -/
structure Touch where
  /-- Required permission. -/
  mode : Effect
  /-- Direct location. -/
  place : Place

/-- Losing ownership affects both access sets. -/
def Site.touches (s : Site) : List Touch :=
  match s.release with
  | .read | .copy => [⟨.read, s.place⟩]
  | .take | .dropAfter => [⟨.read, s.place⟩, ⟨.change, s.place⟩]

private def argTouches : Arg → List Touch
  | .site site => site.touches
  | .temp _ => []

/-- Direct accesses of each operation. Arguments evaluated earlier into
temporaries do not repeat their effects at the point of consumption. -/
def Op.touches : Op → List Touch
  | .read _ site => site.touches
  | .bind dst site => ⟨.change, ⟨.local dst, []⟩⟩ :: site.touches
  | .fill place _ => [⟨.change, place⟩]
  | .pure _ _ args _ | .intrinsic _ _ args => args.flatMap argTouches
  | .scopeEnd locals => locals.map fun i => ⟨.change, ⟨.local i, []⟩⟩
  | .make .. | .enter _ | .leave _ => []

/-- These effects are computed from the body independently of its summaries. -/
def Body.touches (b : Body) : List Touch :=
  b.blocks.flatMap fun block => block.ops.flatMap Op.touches

/-- Convert field ordinals to the names used in the memory model. -/
def fields {ι : Type} (steps : List (Step ι)) : Option Path :=
  steps.mapM fun s => match s with
    | .field i => some ⟨toString i⟩
    | .payload .. | .index _ | .deref | .unionField _ => none

/-- A path to an argument in the caller's memory. -/
abbrev Arguments := Nat → Path

/-- Interpret a signature path in the caller. -/
def ParamPath.resolve (args : Arguments) (p : ParamPath) : Option Path :=
  (fields p.steps).map (args p.input ++ ·)

/-- The corresponding facts table, indexed by formal argument. -/
def Body.table (b : Body) : Effect → List (List ParamPath)
  | .read => b.reads
  | .change => b.changes

/-- A caller protects each path covered by the signature. -/
def Body.claims (b : Body) (args : Arguments) (mode : Effect) : List Path :=
  (b.table mode).flatten.filterMap (ParamPath.resolve args)

/-- A direct effect on a formal, with the receiver substituted by the caller. -/
def Touch.resolve (args : Arguments) (arity : Nat) (t : Touch) : Option Path :=
  match t.place.root with
  | .local i => if i < arity then (fields t.place.steps).map (args i ++ ·) else none
  | .temp _ | .arena _ => none

/-- A formal access is legal when its binder permits it and the corresponding
summary row includes the same field or an ancestor. -/
def Body.checkTouch (b : Body) (t : Touch) : Bool :=
  match fields t.place.steps with
  | none => false
  | some path =>
    match t.place.root with
    | .temp i => decide (i < b.temps.length)
    | .arena _ => false
    | .local i =>
      if i < b.binders.length then
        (t.mode == .read || b.binders[i]? != some .view) &&
        ((b.table t.mode)[i]?).any fun row => row.any fun claim =>
          decide (claim.input = i) &&
          (fields claim.steps).any fun ancestor => decide (ancestor <+: path)
      else decide (i < b.locals.length)

/-- Check all instructions, including unreachable blocks. -/
def Body.checkEffects (b : Body) : Bool :=
  decide (b.binders.length ≤ b.locals.length ∧ b.changes.length = b.binders.length ∧
    b.reads.length = b.binders.length) && b.touches.all b.checkTouch

variable {b : Body} {t : Touch} {args : Arguments} {target : Path}

/-- Every direct access to an actual argument is covered after substitution.
The caller may supply overlapping receivers and may permute the arguments. -/
theorem effect_covered (valid : b.checkEffects = true) (seen : t ∈ b.touches)
    (found : t.resolve args b.binders.length = some target) :
    ∃ path ∈ b.claims args t.mode, path <+: target := by
  simp only [Body.checkEffects, Bool.and_eq_true, List.all_eq_true] at valid
  have ok := valid.2 t seen
  cases h : t.place.root with
  | temp | arena => simp [Touch.resolve, h] at found
  | «local» i =>
    by_cases inside : i < b.binders.length
    · cases f : fields t.place.steps with
      | none => simp [Body.checkTouch, f] at ok
      | some path =>
        simp [Touch.resolve, h, inside, f] at found
        simp only [Body.checkTouch, f, h, ite_eq_left inside, Bool.and_eq_true,
          Option.any_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
        obtain ⟨_, row, atRow, claimed, member, index, ancestor, atPath, bound⟩ := ok
        refine ⟨args i ++ ancestor, List.mem_filterMap.mpr ⟨claimed, ?_, ?_⟩, ?_⟩
        · exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? atRow, member⟩
        · simp [ParamPath.resolve, index, atPath]
        · rw [← found]
          simpa only [List.prefix_append_right_inj] using bound
    · simp [Touch.resolve, h, inside] at found

/-- An arbitrary finite sequence of accesses, each a direct destructive
instruction from this graph. Allowing reordering and repetition also covers
arbitrarily many visits to a loop body. -/
def Changes (b : Body) (args : Arguments) (trace : List Path) : Prop :=
  ∀ target ∈ trace, ∃ t ∈ b.touches, t.mode = .change ∧
    t.resolve args b.binders.length = some target

/-- Every direct change in the trace satisfies the compiler's claimed bound. -/
theorem changes_covered {trace : List Path} (valid : b.checkEffects = true)
    (changes : Changes b args trace) : Covers (b.claims args .change) trace := by
  intro path mem
  obtain ⟨event, seen, eq, hit⟩ := changes path mem
  rw [← eq]
  exact effect_covered valid seen hit

/-- Instantiating the checked Blood summary in the tree memory model preserves
a disjoint caller view across every sequence of direct writes. -/
theorem exported_view_preserved {trace : List Path} {before after : Value} {view : Path}
    (valid : b.checkEffects = true) (disjoint : avoids view (b.claims args .change) = true)
    (changes : Changes b args trace) (writes : ApplyWrites before trace after) :
    after.read view = before.read view :=
  (changes_covered valid changes).preserves disjoint writes

end Blood.Compiler
