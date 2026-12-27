import Blood.Compiler.Erasure

/-! Generate a slot layout, run abstract execution to propose a graph
invariant, then check the invariant and the exit-specific origin obligations.
The verifier never assumes that the generator was correct. -/
namespace Blood.Compiler

/-- Represent each touched formal by the fields the graph actually uses.
An unused formal stays present as a single slot. -/
def Body.parameters (b : Body) : List Place :=
  (List.range b.binders.length).flatMap fun i =>
    let seen := b.touches.filterMap fun touch =>
      if touch.place.root = .local i then some touch.place else none
    if seen.isEmpty then [slot i] else seen.eraseDups

/-- A record and an overlapping part cannot be allocated as separate owners. -/
def Separate (p q : Place) : Prop :=
  p.root ≠ q.root ∨
    (¬ p.steps.map Step.eraseIndex <+: q.steps.map Step.eraseIndex ∧
     ¬ q.steps.map Step.eraseIndex <+: p.steps.map Step.eraseIndex)

instance (p q : Place) : Decidable (Separate p q) := by
  unfold Separate
  infer_instance

/-- A scalar subscript of a shared parameter is only an initialization
fact. Its bits always come from memory at the evaluated address. -/
def Body.sharedIndex (b : Body) (p : Place) : Bool :=
  match p.root, p.steps with
  | .local i, [.index _] => b.binders[i]? == some .view && (b.typeOf p).any Ty.bits
  | _, _ => false

/-- Distinct registers may address the same read-only scalar element.
Overlapping ownership or mutable permissions still require separation. -/
def Body.Compatible (b : Body) (p q : Place) : Prop :=
  p ≠ q ∧ (Separate p q ∨ (b.sharedIndex p = true ∧ b.sharedIndex q = true))

instance (b : Body) (p q : Place) : Decidable (b.Compatible p q) := by
  unfold Body.Compatible
  infer_instance

/-- Stable slot layout with no duplicated owner or ambiguous write. -/
def Body.layoutOK (b : Body) : Bool :=
  decide (b.parameters.Pairwise b.Compatible) && b.parameters.all fun p =>
    (b.typeOf p).any fun ty => ty != .never

/-- Initial contents of an input slot, before any instruction runs. -/
def Body.initialCell {α : Type} (b : Body) (labels : Place → α) (p : Place) : Cell α :=
  match b.typeOf p with
  | some (.view _) | some (.slice _) => .loan (.held p)
  | some (.named ..) | some (.array ..) | some .text => .owner (labels p)
  | some .unit | some .bool | some (.int ..) => .bits
  | none | some .never | some (.mut _) | some (.closure ..) |
    some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
    some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => .hole

/-- Formals start full and all other slots start empty. -/
def Body.start {α : Type} (b : Body) (labels : Place → α) : Store α :=
  let inputs := b.parameters.map fun p => (p, b.initialCell labels p)
  let locals := (List.range b.locals.length).drop b.binders.length
  inputs ++ (locals.map fun i => (slot i, .hole)) ++ (List.range b.temps.length).map (temp ·, .hole)

/-- Abstract entry does not depend on the caller's choice of resource IDs. -/
def Body.input (b : Body) : Store Unit := b.start (fun _ => ())

/-- The caller retains the slots passed by reference. A moved parameter
belongs to the callee and must be accounted for separately. -/
def Body.retained (b : Body) : List Place :=
  b.parameters.filter fun p => match p.root with
    | .local i => b.binders[i]? != some .move
    | .temp _ | .arena _ => false

/-- Every borrowed input has its original shape again on a structured exit. -/
def Body.restored (b : Body) {α : Type} (s : Store α) : Bool :=
  b.retained.all fun p => (s.lookup p).map Cell.erase == b.input.lookup p

/-- Owners can cross the boundary in a borrowed slot or in the one value
sent to the caller. Unused moved parameters and stale temporaries fail. -/
def Body.accounted (b : Body) {α : Type} (t : Nat) (s : Store α) : Bool :=
  s.all fun (p, v) => decide (p ∈ temp t :: b.retained) || v.free

/-- Structured exits identify their outgoing register. -/
def Body.closeAt (b : Body) (term : Term) (s : Store Unit) : Bool :=
  match term with
  | .ret t | .raise _ t => b.accounted t s
  | .jump _ | .branch .. | .trap | .unreachable => true

/-- A storage claim may cover a whole enclosing record. A forwarded borrow
must identify the exact incoming holder. -/
def Source.covers (claim : Source) (lender : Lender) : Prop :=
  match claim, lender with
  | .storage i steps, .storage p =>
      p.root = .local i ∧ steps <+: p.steps.map Step.eraseIndex
  | .held i steps, .held p =>
      p.root = .local i ∧ steps = p.steps.map Step.eraseIndex
  | .held .., .storage _ | .storage .., .held _ => False

instance (claim : Source) (lender : Lender) : Decidable (claim.covers lender) := by
  cases claim <;> cases lender <;> unfold Source.covers <;> infer_instance

/-- Executable test of a claim against the actual source of a returned view. -/
def Source.matchesLoan (claim : Source) (lender : Lender) : Bool :=
  decide (claim.covers lender)

/-- An origin has to occur in the row of the exact output slot. -/
def Body.listedAt (b : Body) (path : List (Step Unit)) (lender : Lender) : Bool :=
  (b.origins[0]?).any fun rows => rows.any fun row =>
    row.output == path && row.kind == .view && row.sources.any (·.matchesLoan lender)

/-- Output rows distinguish record fields but abstract array indices. -/
def Shape.output (shape : Shape) (index : Nat) : List (Step Unit) :=
  match shape with
  | .record .. => [.field index]
  | .array => [.element]

/-- Check that the package shape agrees with the result declaration. -/
def Shape.fits (shape : Shape) (size : Nat) (ty : Ty) : Bool :=
  match shape, ty with
  | .record _ fields, .named .. => fields.length == size
  | .array, .array n _ => size == n
  | .record .., _ | .array, _ => false

/-- A direct borrow must refer to storage retained by the caller. A forwarded
loan comes from an incoming view and keeps its own external provenance. -/
def Body.survives (b : Body) (s : Store Unit) : Lender → Bool
  | .storage p => decide (p ∈ b.retained) && (Store.fetch p s).isSome
  | .held p => decide (p ∈ b.parameters) && b.input.lookup p == some (.loan (.held p))

/-- Each output view has its own origin obligation. -/
def Body.loanOK (b : Body) (s : Store Unit) (path : List (Step Unit)) (l : Lender) : Bool :=
  b.listedAt path l && b.survives s l

/-- A failure carries an owner or an empty record in this fragment. -/
def Cell.errorOK {α : Type} : Cell α → Bool
  | .owner _ | .package (.record _ []) [] => true
  | .package .. | .loan _ | .bits | .hole => false

/-- Check the complete output operand. The caller supplies the origin
and lifetime test to apply at each returned loan. -/
def Body.outputWith (b : Body) (check : List (Step Unit) → Lender → Bool)
    (term : Term) (s : Store Unit) : Bool :=
  match term with
  | .ret t =>
    match b.types[b.result]?, Store.fetch (temp t) s with
    | some (.view _), some (.loan lender) => check [] lender
    | some ty, some (.package shape sources) =>
      shape.fits sources.length ty &&
        sources.zipIdx.all fun (l, i) => check (shape.output i) l
    | some ty, some .bits => ty.bits
    | some ty, some (.owner _) => ty.resource
    | none, _ | some _, none | some _, some .hole |
      some _, some (.loan _) => false
  | .raise _ t => (Store.fetch (temp t) s).any Cell.errorOK
  | .jump _ | .branch .. | .trap => true
  | .unreachable => false

/-- The standalone checker requires a shared origin row. -/
def Body.outputOK (b : Body) (term : Term) (s : Store Unit) : Bool :=
  b.outputWith (b.loanOK s) term s

/-- Inspect the states after each block's instructions, before dispatch. -/
def Routed.checkOutputs (p : Routed) (cert : Graph.Certificate (Store Unit) (p.size + p.size)) :
    Bool :=
  (List.finRange p.size).all fun ix =>
    (cert (p.last ix)).all fun s =>
      p.val.outputOK (p.val.blocks.get ix).term s && p.val.closeAt (p.val.blocks.get ix).term s

/-- Verification evidence for an exported body. -/
structure Verified (b : Body) where
  /-- All operands and effect claims check. -/
  typed : b.typed = true
  /-- The slot layout is a valid partition of the represented places. -/
  layout : b.layoutOK = true
  /-- All successors are defined. -/
  routed : b.routed = true
  /-- The untrusted finite invariant. -/
  cert : Graph.Certificate (Store Unit) (b.blocks.length + b.blocks.length)
  /-- The generated states are inductive and discharge ownership at exits. -/
  closed : let p : Routed := ⟨b, routed⟩
           Graph.validate p.code runBlock b.restored cert (p.first p.entry) b.input = true
  /-- All returned views carry an appropriate lender. -/
  outputs : Routed.checkOutputs ⟨b, routed⟩ cert = true

/-- Compute a proof-carrying certificate. The work bound limits only search. -/
def verify (b : Body) (budget : Nat) : Option (Verified b) := do
  if typed : b.typed then
    if layout : b.layoutOK then
      have routed : b.routed = true := by
        simp only [Body.typed, Bool.and_eq_true] at typed
        exact typed.1.1.1.1.1
      let p : Routed := ⟨b, routed⟩
      let c ← Graph.certify p.code runBlock b.restored (p.first p.entry) b.input budget
      if checked : p.checkOutputs c.val then
        return ⟨typed, layout, routed, c.val, c.property, checked⟩
      else none
    else none
  else none

end Blood.Compiler
