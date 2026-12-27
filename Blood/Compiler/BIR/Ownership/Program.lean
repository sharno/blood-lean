import Blood.Compiler.BIR.Ownership.Lift

namespace Blood.Compiler.BIR.Ownership

/-- Wire ordinals and their ownership actions are in one-to-one
correspondence before lowering drops to individual store steps. -/
structure Code where
  /-- One action per wire instruction, in execution order. -/
  actions : List Action
  /-- Unmodified control flow. -/
  term : Term
deriving DecidableEq

/-- There are no incoming edges to the middle of an instruction.
The four preceding operations suffice for checking a full-string slice. -/
def history (block : Wire.Block) (i : Nat) : List Wire.Operation :=
  ((block.insts.take i).reverse.map Wire.Instruction.op)

/-- Check the full block, even if some branch does not reach it. -/
def Storage.block (s : Storage) (b : Wire.Block) : Option Code := do
  let actions ← b.insts.zipIdx.mapM fun (ins, i) => s.instruction (history b i) ins
  return ⟨actions, ← s.terminator b.term⟩

/-- Every row of a successful partial translation has the same index
as the input, including the end of the list. -/
theorem mapped {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = some ys) :
    xs.length = ys.length ∧ ∀ i : Nat, xs[i]?.bind f = ys[i]? := by
  induction xs generalizing ys with
  | nil =>
    cases ok
    exact ⟨rfl, fun i => by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨_, first, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, tail, final⟩ := Option.bind_eq_some_iff.mp rest
    cases final
    obtain ⟨length, each⟩ := ih tail
    exact ⟨congrArg Nat.succ length, fun i => by cases i with
      | zero => exact first
      | succ i => exact each i⟩

variable {s : Storage} {b : Wire.Block} {c : Code} {i : Nat} {ins : Wire.Instruction}

/-- Indexed relationship between the raw block and the ownership code. -/
structure Matches (s : Storage) (b : Wire.Block) (c : Code) : Prop where
  /-- No instruction, including an implicit drop, has disappeared. -/
  length : b.insts.length = c.actions.length
  /-- The lifting proof is for the precise preceding operations. -/
  atIndex : ∀ {i ins}, b.insts[i]? = some ins →
    ∃ a, c.actions[i]? = some a ∧ s.instruction (history b i) ins = some a
  /-- Preserve the actual terminator. -/
  control : s.terminator b.term = some c.term

theorem Storage.matches (ok : s.block b = some c) : Matches s b c := by
  obtain ⟨actions, translated, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨term, control, result⟩ := Option.bind_eq_some_iff.mp more
  cases result
  obtain ⟨length, each⟩ := mapped translated
  simp only [List.length_zipIdx] at length
  refine ⟨length, ?_, control⟩
  intro i ins hit
  have valid := (List.getElem?_eq_some_iff.mp hit).choose
  rw [length] at valid
  refine ⟨_, List.getElem?_eq_getElem valid, ?_⟩
  simpa only [List.getElem?_zipIdx, hit, Option.map_some, Nat.zero_add,
    Option.bind_some, List.getElem?_eq_getElem valid] using each i

/-- The two extra registers are private to a destructor. The owner
moves there before consumption, so revocation takes effect even when
a new value is written to the identical slot immediately afterwards. -/
def Storage.release (s : Storage) (p : Place) : List Op :=
  let scratch := s.fn.code.regs.length
  [.read scratch ⟨p, .move, .take⟩,
    .intrinsic (scratch + 1) .releaseText [.temp scratch]]

/-- Observable events at each intermediate cut, including the empty
destination between the two halves of a replacing store. -/
def Action.steps (s : Storage) : Action → List Op
  | .run op => [op]
  | .drop target => s.release target
  | .expire id => [.scopeEnd [id]]
  | .replace target src => s.release target ++ [.fill target src]

/-- Flattening only expands implicit destruction. -/
def Code.expand (s : Storage) (c : Code) : Block :=
  ⟨c.actions.flatMap (Action.steps s), c.term⟩

/-- The original checked graph has no explicit destruction operation. -/
def Action.source : Action → List Op
  | .run op => [op]
  | .drop _ | .expire _ => []
  | .replace target src => [.fill target src]

/-- Source-level projection, for comparison only. -/
def Code.source (c : Code) : Block := ⟨c.actions.flatMap Action.source, c.term⟩

/-- Lexical scope markers are absent from the physical instruction list.
This erasure is never used in the ownership execution. -/
def emitted (b : Block) : Block :=
  { b with ops := b.ops.filter fun op => !(op matches .scopeEnd _) }

/-- Wire conventions are part of the input, independently of the graph. -/
def binder : Wire.Convention → Binder
  | .read => .view
  | .move => .move
  | .inout => .mut

/-- Inputs carried by the compiler graph that are absent from linked BIR.
These are claims checked in Lean against the independently lifted code. -/
structure Claims where
  /-- May-read paths. -/
  reads : List (List ParamPath)
  /-- May-change paths. -/
  changes : List (List ParamPath)
  /-- Permitted lenders for the result. -/
  origins : List (List ResultOrigin)
deriving DecidableEq

/-- Extract only assertions, never instructions or operand types. -/
def claims (b : Body) : Claims := ⟨b.reads, b.changes, b.origins⟩

/-- Full ownership execution, including drops and replacements. Slice
element types and field projections come from the actual module. -/
def Storage.body (s : Storage) (cs : List Code) (spec : Claims) : Body :=
  ⟨s.types, graphFields s.physical, s.fn.code.params.map (binder ·.mode), s.locals,
    s.fn.code.regs.map Wire.Id.index ++ s.scratch,
    s.fn.code.result.index, 0, cs.map (Code.expand s),
    spec.reads, spec.changes, spec.origins, []⟩

/-- Link an existing checked graph modulo only lexical scope markers,
implicit drops and unused suffix types added by the linker. -/
def corresponds (s : Storage) (cs : List Code) (b : Body) : Bool :=
  b.entry == 0 && b.errors.isEmpty &&
    s.types.take b.types.length == b.types &&
    b.binders == s.fn.code.params.map (binder ·.mode) &&
    b.locals == s.locals && b.temps == s.fn.code.regs.map Wire.Id.index &&
    b.result == s.fn.code.result.index && b.projections.all (acceptsProjection s.physical) &&
    b.blocks.map emitted == cs.map Code.source

end Blood.Compiler.BIR.Ownership
