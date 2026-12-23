import Blood.Compiler.Callback.Link
import Blood.Compiler.Return

/-! Returned-view provenance through a higher-order call. The outer
driver may describe either its argument or the closure as a lender. The
literal's checked post-states resolve which caller locations can flow
through that closure, without identifying the closure itself as storage. -/
namespace Blood.Compiler.Callback.View

/-- Optional actual passed alongside the closure. -/
inductive Supply where
  /-- The closure takes no explicit argument. -/
  | closed
  /-- A shared view of an enclosing formal, prepared at this register. -/
  | withView (id reg : Nat)
deriving DecidableEq

/-- The argument list before appending the closure itself. -/
def Supply.args : Supply → List Arg
  | .closed => []
  | .withView i _ => [.site (site i)]

/-- The literal's explicit arguments follow its captures. -/
def Supply.wires : Supply → List Wire
  | .closed => []
  | .withView i r => [⟨i, [], r, .shared⟩]

private def textView (b : Body) (id : Nat) : Bool :=
  match b.types[id]? with
  | some (.view elem) => b.types[elem]? == some .text
  | none | some .unit | some .never | some .bool | some (.int ..) | some .text |
    some (.array ..) | some (.named ..) | some (.mut _) | some (.slice _) |
    some (.closure ..) |
    some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
    some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => false

/-- Both closure signatures are resolved in their own type tables. -/
def signature (b : Body) (place : Place) (supply : Supply) : Bool :=
  match b.typeOf place with
  | some (.closure params ret false) =>
    params.length == supply.args.length && textView b ret &&
      params.all fun (mode, i) => mode == .view && textView b i
  | none | some .unit | some .never | some .bool | some (.int ..) | some .text |
    some (.array ..) | some (.named ..) | some (.mut _) | some (.slice _) |
    some (.view _) | some (.closure ..) |
    some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
    some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => false

private def boundary (b : Body) : Bool :=
  b.routed && b.checkEffects && b.errors.isEmpty && b.types.all b.supports &&
    b.changes.all List.isEmpty && b.binders.all (· == .view) && textView b b.result

/-- The driver's exact instruction list must return the callback's result.
Every potential lender position must be advertised to its caller. -/
def forwards (driver : Procedure) (supply : Supply) : Bool :=
  let d := driver.outer
  let b := d.body
  let arity := supply.args.length
  driver.literals.isEmpty && boundary b && b.binders.length == arity + 1 &&
  signature b (slot arity) supply &&
  (List.range b.binders.length).all (fun i => b.listedAt [] (.held (slot i))) &&
  match supply, b.blocks with
  | .closed, [⟨[.invoke dst 0 [] []], .ret result⟩] =>
    dst == result && b.termOK (.ret result)
  | .withView .., [⟨[.read src origin, .invoke dst 1 args [.view]], .ret result⟩] =>
    origin == site 0 && args == [.site (site 0)] && dst == result && b.termOK (.ret result) &&
      d.typeAt (slot 0) == some (.view .text) && d.typeAt (temp src) == some (.view .text)
  | .closed, _ | .withView .., _ => false

/-- Reconstruct one invocation of a particular literal. -/
structure Plan where
  /-- The exact code entered. -/
  body : Body
  /-- Capture and argument substitution in the literal. -/
  wiring : Forward
  /-- Resolved element type of the returned view. -/
  elem : Nat
deriving DecidableEq

private def parse (program : List Procedure) (owner : Procedure) (supply : Supply)
    (fnReg id : Nat) (sites : List Site) (dst : Nat) (call : Call) (result : Nat) :
    Option Plan := do
  let decl := owner.outer
  let b := decl.body
  guard (boundary b && dst == result && b.termOK (.ret result) &&
    signature b (temp fnReg) supply && call.args == supply.args ++ [.temp fnReg])
  let target ← resolve program decl call
  guard (forwards target supply)
  let lit ← owner.literals[id]?
  let captures ← sites.mapM capture
  guard (ordered lit captures supply.args.length && boundary lit.body)
  let .view elem ← lit.body.types[lit.body.result]? | none
  let inner := {decl with body := lit.body}
  let env := captures.map fun i => Wire.mk i [] fnReg .shared
  let args := env ++ supply.wires
  guard (args.zipIdx.all fun (w, i) =>
    b.binders[w.input]? == some .view && agree (decl.typeAt w.place) (inner.typeAt (slot i)))
  return ⟨lit.body, ⟨call.target, args, result⟩, elem⟩

/-- Recheck the exact client, including the evaluation and acquisition of
any explicit view argument before construction of the callback. -/
def decode (program : List Procedure) (owner : Procedure) : Option Plan := do
  let [⟨ops, .ret result⟩] := owner.outer.body.blocks | none
  match ops with
  | [.closure reg id sites, .call dst call] =>
    parse program owner .closed reg id sites dst call result
  | [.read src ⟨⟨.local i, []⟩, .view, .read⟩, .closure reg id sites, .call dst call] =>
    let d := owner.outer
    guard (d.typeAt (slot i) == some (.view .text) && d.typeAt (temp src) == some (.view .text)
      && src != reg)
    parse program owner (.withView i src) reg id sites dst call result
  | _ => none

/-- Independent post-state evidence for every path through the literal. -/
structure Verified (program : List Procedure) (owner : Procedure) where
  /-- The reconstructed invocation. -/
  plan : Plan
  /-- Checked against the complete outer operation lists and resolved callee. -/
  found : decode program owner = some plan
  /-- Dynamic graph invariant for the literal. -/
  literal : Compiler.Verified plan.body
  /-- The returned view's element has been resolved. -/
  result : plan.body.types[plan.body.result]? = some (.view plan.elem)
  /-- All accesses are covered after reordering the enclosing arguments. -/
  effects : plan.wiring.effects owner.outer.body plan.body = true
  /-- Every possible return source survives substitution and is reported. -/
  listed : literal.candidates.all (fun loan =>
    (plan.wiring.liftLoan loan).any fun dst =>
      owner.outer.body.listedAt dst.output dst.lender) = true

/-- Generate a checked literal and discharge all its caller obligations. -/
def verify (program : List Procedure) (owner : Procedure) (fuel : Nat) :
    Option (Verified program owner) := do
  match found : decode program owner with
  | none => none
  | some p =>
    let v ← Compiler.verify p.body fuel
    if result : p.body.types[p.body.result]? = some (.view p.elem) then
      if effects : p.wiring.effects owner.outer.body p.body then
        if listed : v.candidates.all (fun loan =>
            (p.wiring.liftLoan loan).any fun dst => owner.outer.body.listedAt dst.output dst.lender) then
          return ⟨p, found, v, result, effects, listed⟩
        else none
      else none
    else none

variable {program : List Procedure} {owner : Procedure} (v : Verified program owner)
  {α : Type} {labels : Place → α} {i t : Nat} {block : Block}
  {st out : Store α} {outer inner : Arguments}

/-- Even a repeated visit to a branch in the callback has an executable
block. The call graph carries the literal's own proof. -/
theorem Verified.progress
    (ran : Arrives v.plan.body runBlock (v.plan.body.start labels) i st) :
    ∃ blk next, v.plan.body.blocks[i]? = some blk ∧ runBlock blk st = some next :=
  v.literal.progress ran

theorem Verified.covers (binds : v.plan.wiring.Binds outer inner) (mode : Effect) :
    Covers (owner.outer.body.claims outer mode) (v.plan.body.claims inner mode) :=
  Forward.covers v.effects binds mode

/-- Candidates after substituting both the closure's captured environment
and the argument supplied by the driver. -/
def Verified.sources : List Borrow :=
  v.literal.candidates.filterMap v.plan.wiring.liftLoan

/-- The source actually returned by the literal is a surviving lender.
The outer result row covers the very same location, also when the view
comes from a field of a captured record or a forwarded view argument. -/
theorem Verified.view (binds : v.plan.wiring.Binds outer inner)
    (ran : Arrives v.plan.body runBlock (v.plan.body.start labels) i st)
    (found : v.plan.body.blocks[i]? = some block) (done : runBlock block st = some out)
    (returned : block.term = .ret t) :
    v.plan.body.restored out = true ∧
    ∃ src dst, Store.fetch (temp t) out = some (.loan src) ∧ Survives v.plan.body out src ∧
      Borrow.mk [] dst ∈ v.sources ∧ Reports owner.outer.body dst ∧
      ∀ held values, ∃ path, src.location inner held values = some path ∧
        dst.location outer held values = some path := by
  obtain ⟨src, got, lives, _⟩ := v.literal.view ran found done returned v.result
  have member := v.literal.root_candidate ran found done returned got
  have seen := List.all_eq_true.mp v.listed _ member
  simp only [Option.any_eq_true] at seen
  obtain ⟨dst, mapped, reports⟩ := seen
  have same := Forward.same_lender binds mapped
  have shape : dst.output = [] := (same id (fun _ => 0)).1
  have actual : dst ∈ v.sources := List.mem_filterMap.mpr ⟨_, member, mapped⟩
  refine ⟨v.literal.clean ran found done returned, src, dst.lender, got, lives, ?_, ?_, ?_⟩
  · rw [← shape]
    exact actual
  · rw [shape] at reports
    exact reports_of_check reports
  · intro held values
    obtain ⟨path, hit⟩ := lives.located inner held values
    exact ⟨path, hit, (same held values).2.trans hit⟩

end Blood.Compiler.Callback.View
