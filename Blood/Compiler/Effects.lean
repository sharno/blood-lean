import Blood.Compiler.Schema
import Blood.Memory

/-! Recheck the direct read and change summaries of exported graphs. The
projection supports fields and indexed elements. Reject indirect places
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
  | .call _ invocation => invocation.args.flatMap argTouches
  | .closure _ _ captures => captures.flatMap Site.touches
  | .invoke _ _ args _ => args.flatMap argTouches
  | .bind dst site => ⟨.change, ⟨.local dst, []⟩⟩ :: site.touches
  | .fill place _ => [⟨.change, place⟩]
  | .pure _ _ args _ | .intrinsic _ _ args => args.flatMap argTouches
  | .scopeEnd locals => locals.map fun i => ⟨.change, ⟨.local i, []⟩⟩
  | .make .. | .enter _ | .leave _ => []

/-- These effects are computed from the body independently of its summaries. -/
def Body.touches (b : Body) : List Touch :=
  b.blocks.flatMap fun block => block.ops.flatMap Op.touches

/-- Forget an index register when crossing a function boundary. -/
def Step.eraseIndex {ι : Type} : Step ι → Step Unit
  | .field i => .field i
  | .index _ => .element
  | .payload variant i => .payload variant i
  | .deref => .deref
  | .unionField i => .unionField i

/-- Only direct fields and elements are in the access semantics. -/
def Step.direct {ι : Type} : Step ι → Bool
  | .field _ | .index _ => true
  | .payload .. | .deref | .unionField _ => false

/-- The value of each index register at one particular instruction. -/
abbrev Indices := Nat → Nat

/-- A concrete access uses the evaluated index. Equal values from unrelated
registers designate the same element. -/
def Step.denote (values : Indices) : Step Nat → Field
  | .field i => ⟨toString i⟩
  | .index t => ⟨"[" ++ toString (values t) ++ "]"⟩
  | .payload v i => ⟨"variant " ++ toString v ++ "." ++ toString i⟩
  | .deref => ⟨"*"⟩
  | .unionField i => ⟨"union " ++ toString i⟩

/-- The tree memory model has no wildcard field. Stop at the parent of the
first wildcard so a summary protects *all* indices and their descendants. -/
def commonParent : List (Step Unit) → Path
  | [] => []
  | .field i :: rest => ⟨toString i⟩ :: commonParent rest
  | .index _ :: _ | .payload .. :: _ | .deref :: _ | .unionField _ :: _ => []

/-- A wildcard claim stays a bound for every evaluation of the actual indices. -/
theorem index_bound {claim : List (Step Unit)} {steps : List (Step Nat)}
    (bound : claim <+: steps.map Step.eraseIndex) (values : Indices) :
    commonParent claim <+: steps.map (Step.denote values) := by
  induction claim generalizing steps with
  | nil => simp [commonParent]
  | cons head tail ih =>
    cases steps with
    | nil => simp at bound
    | cons s rest =>
      simp at bound
      obtain ⟨rfl, next⟩ := bound
      cases s <;> simp [commonParent, Step.eraseIndex, Step.element, Step.denote, ih next]

/-- A path to an argument in the caller's memory. -/
abbrev Arguments := Nat → Path

/-- Interpret a signature path in the caller. -/
def ParamPath.resolve (args : Arguments) (p : ParamPath) : Path :=
  args p.input ++ commonParent p.steps

/-- The corresponding facts table, indexed by formal argument. -/
def Body.table (b : Body) : Effect → List (List ParamPath)
  | .read => b.reads
  | .change => b.changes

/-- A caller protects each path covered by the signature. -/
def Body.claims (b : Body) (args : Arguments) (mode : Effect) : List Path :=
  (b.table mode).flatten.map (ParamPath.resolve args)

/-- A destructive use of an input passed by move changes private storage.
Its acquisition is still a read and its identity is tracked by the store. -/
def Touch.external (binders : List Binder) (i : Nat) (t : Touch) : Bool :=
  decide (i < binders.length) && !(t.mode == .change && binders[i]? == some .move)

/-- A caller-visible effect with the actual receiver substituted. -/
def Touch.resolve (args : Arguments) (binders : List Binder) (values : Indices) (t : Touch) : Option Path :=
  match t.place.root with
  | .local i =>
    if t.external binders i then some (args i ++ t.place.steps.map (Step.denote values)) else none
  | .temp _ | .arena _ => none

/-- A formal access is legal when its binder permits it and the corresponding
summary row includes the same field or an ancestor. -/
def Body.checkTouch (b : Body) (t : Touch) : Bool :=
  t.place.steps.all Step.direct &&
  match t.place.root with
  | .temp i => decide (i < b.temps.length)
  | .arena _ => false
  | .local i =>
    if t.external b.binders i then
      (t.mode == .read || b.binders[i]? != some .view) &&
      ((b.table t.mode)[i]?).any fun row => row.any fun claim =>
        decide (claim.input = i ∧ claim.steps <+: t.place.steps.map Step.eraseIndex)
    else decide (i < b.locals.length)

/-- Check all instructions, including unreachable blocks. -/
def Body.checkEffects (b : Body) : Bool :=
  decide (b.binders.length ≤ b.locals.length ∧ b.changes.length = b.binders.length ∧
    b.reads.length = b.binders.length) && b.touches.all b.checkTouch

variable {b : Body} {t : Touch} {args : Arguments} {target : Path}

/-- Every direct access to an actual argument is covered after substitution.
The caller may supply overlapping receivers and may permute the arguments. -/
theorem effect_covered {values : Indices} (valid : b.checkEffects = true) (seen : t ∈ b.touches)
    (found : t.resolve args b.binders values = some target) :
    ∃ path ∈ b.claims args t.mode, path <+: target := by
  simp only [Body.checkEffects, Bool.and_eq_true, List.all_eq_true] at valid
  have ok := valid.2 t seen
  cases h : t.place.root with
  | temp | arena => simp [Touch.resolve, h] at found
  | «local» i =>
    by_cases inside : t.external b.binders i = true
    · simp [Touch.resolve, h, inside] at found
      simp only [Body.checkTouch, h, ite_eq_left inside, Bool.and_eq_true,
        Option.any_eq_true, List.any_eq_true, decide_eq_true_eq] at ok
      obtain ⟨_, _, row, atRow, claim, member, index, bound⟩ := ok
      refine ⟨claim.resolve args, List.mem_map.mpr ⟨claim, ?_, rfl⟩, ?_⟩
      · exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? atRow, member⟩
      · rw [← found]
        simpa only [ParamPath.resolve, index, List.prefix_append_right_inj] using
          index_bound bound values
    · simp [Touch.resolve, h, inside] at found

/-- An arbitrary finite sequence of accesses, each a direct destructive
instruction from this graph. Allowing reordering and repetition also covers
arbitrarily many visits to a loop body. -/
def Changes (b : Body) (args : Arguments) (trace : List Path) : Prop :=
  ∀ target ∈ trace, ∃ t ∈ b.touches, t.mode = .change ∧
    ∃ values, t.resolve args b.binders values = some target

/-- Every direct change in the trace satisfies the compiler's claimed bound. -/
theorem changes_covered {trace : List Path} (valid : b.checkEffects = true)
    (changes : Changes b args trace) : Covers (b.claims args .change) trace := by
  intro path mem
  obtain ⟨event, seen, eq, _, hit⟩ := changes path mem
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
