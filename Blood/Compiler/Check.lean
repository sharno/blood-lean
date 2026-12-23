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
  p.root ≠ q.root ∨ (¬ p.steps <+: q.steps ∧ ¬ q.steps <+: p.steps)
  deriving Decidable

/-- The flat slot representation requires only disjoint, inhabited formals.
Aliasing through incoming views is represented separately by held lenders. -/
def Body.layoutOK (b : Body) : Bool :=
  decide (b.parameters.Pairwise Separate) && b.parameters.all fun p =>
    (b.typeOf p).any fun ty => ty != .never

/-- Initial contents of an input slot, before any instruction runs. -/
def Body.initialCell {α : Type} (b : Body) (labels : Place → α) (p : Place) : Cell α :=
  match b.typeOf p with
  | some (.view _) => .loan (.held p)
  | some (.named ..) | some (.array ..) | some .text => .owner (labels p)
  | some .unit | some .bool | some (.int ..) => .bits
  | none | some .never | some (.slice _) | some (.mut _) => .hole

/-- Formals start full and all other slots start empty. -/
def Body.start {α : Type} (b : Body) (labels : Place → α) : Store α :=
  let inputs := b.parameters.map fun p => (p, b.initialCell labels p)
  let locals := (List.range b.locals.length).drop b.binders.length
  inputs ++ (locals.map fun i => (slot i, .hole)) ++ (List.range b.temps.length).map (temp ·, .hole)

/-- Abstract entry does not depend on the caller's choice of resource IDs. -/
def Body.input (b : Body) : Store Unit := b.start (fun _ => ())

/-- A structured exit must restore every input slot, and neither locals nor
temporaries may retain an owner. This fragment returns scalars or views. -/
def Body.restored (b : Body) {α : Type} (s : Store α) : Bool :=
  (b.parameters.all fun p => (s.lookup p).map Cell.erase == b.input.lookup p) &&
  s.all fun (p, v) => decide (p ∈ b.parameters) || v.free

/-- A storage claim may cover a whole enclosing record. A forwarded borrow
must identify the exact incoming holder. -/
def Source.covers (claim : Source) (lender : Lender) : Prop :=
  match claim, lender with
  | .storage i steps, .storage p =>
      p.root = .local i ∧ ∃ a b, fields steps = some a ∧ fields p.steps = some b ∧ a <+: b
  | .held i steps, .held p =>
      p.root = .local i ∧ fields steps = fields p.steps ∧ (fields steps).isSome
  | .held .., .storage _ | .storage .., .held _ => False

/-- Executable test of a claim against the actual source of a returned view. -/
def Source.matchesLoan (claim : Source) (lender : Lender) : Bool :=
  match claim, lender with
  | .storage i steps, .storage p =>
    p.root == .local i &&
    (fields steps).any fun a => (fields p.steps).any fun b => decide (a <+: b)
  | .held i steps, .held p =>
    p.root == .local i && fields steps == fields p.steps && (fields steps).isSome
  | .held .., .storage _ | .storage .., .held _ => false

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
  | .storage p => decide (p ∈ b.parameters) && (Store.fetch p s).isSome
  | .held p => decide (p ∈ b.parameters) && b.input.lookup p == some (.loan (.held p))

/-- Each output view has its own origin obligation. -/
def Body.loanOK (b : Body) (s : Store Unit) (path : List (Step Unit)) (l : Lender) : Bool :=
  b.listedAt path l && b.survives s l

/-- Check the complete output operand, including every contained view. -/
def Body.outputOK (b : Body) (term : Term) (s : Store Unit) : Bool :=
  match term with
  | .ret t =>
    match b.types[b.result]?, Store.fetch (temp t) s with
    | some (.view _), some (.loan lender) => b.loanOK s [] lender
    | some ty, some (.package shape sources) =>
      shape.fits sources.length ty &&
        sources.zipIdx.all fun (l, i) => b.loanOK s (shape.output i) l
    | some ty, some .bits => ty.bits
    | none, _ | some _, none | some _, some .hole | some _, some (.owner _) |
      some _, some (.loan _) => false
  | .jump _ | .branch .. | .trap => true
  | .raise .. | .unreachable => false

/-- Inspect the states after each block's instructions, before dispatch. -/
def Routed.checkOutputs (p : Routed) (cert : Graph.Certificate (Store Unit) (p.size + p.size)) :
    Bool :=
  (List.finRange p.size).all fun ix =>
    (cert (p.last ix)).all (p.val.outputOK (p.val.blocks.get ix).term)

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
