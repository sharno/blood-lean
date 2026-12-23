import Blood.Compiler.Link

/-! Interpret a helper's accesses and returned loans in its caller. The
caller may pass subrecords or change the order of inputs. Rebinding a loan
through a scalar copy fails, since the copy lives in the forwarding frame. -/
namespace Blood.Compiler

/-- Complete callee argument paths in the original caller's memory. -/
def Wire.path (w : Wire) : Path := w.fields.map fun i => ⟨toString i⟩

/-- Agreement is required for each supplied argument. Values of an argument
environment outside the function arity are irrelevant. -/
def Forward.Binds (f : Forward) (outer inner : Arguments) : Prop :=
  ∀ i w, f.args[i]? = some w → inner i = outer w.input ++ w.path

/-- Every well-formed argument list induces an environment. -/
theorem Forward.binds (f : Forward) (outer : Arguments) :
    ∃ inner, f.Binds outer inner := by
  refine ⟨fun i => match f.args[i]? with
    | some w => outer w.input ++ w.path
    | none => [], ?_⟩
  intro i w hit
  simp [hit]

/-- Check every effect in the callee, even an overapproximation. A write
must use an exclusive argument. -/
def Forward.bound (f : Forward) (caller : Body) (mode : Effect) (claim : ParamPath) : Bool :=
  (f.args[claim.input]?).any fun w =>
    (mode == .read || w.passing == .exclusive) &&
    (caller.table mode).flatten.any fun row =>
      decide (row.input = w.input ∧ commonParent row.steps <+: w.path ++ commonParent claim.steps)

/-- The callee's claims on both reads and writes must compose. -/
def Forward.effects (caller callee : Body) (f : Forward) : Bool :=
  [Effect.read, .change].all fun mode =>
    (callee.table mode).flatten.all (f.bound caller mode)

/-- Substitute an actual below a direct parameter path. Only a parameter
may survive a return. Neither a callee temporary nor a copied argument does. -/
def Forward.rebase (f : Forward) (p : Place) : Option Place := do
  let .local i := p.root | none
  let w ← f.args[i]?
  match w.passing with
  | .scalar => none
  | .shared | .exclusive => return ⟨.local w.input, w.place.steps ++ p.steps⟩

/-- Keep the distinction between storage and a borrow held in storage. -/
def Forward.loan (f : Forward) (l : Lender) : Option Lender :=
  match l with
  | .storage p => (f.rebase p).map Lender.storage
  | .held p => (f.rebase p).map Lender.held

/-- The output component itself keeps its position across the tail call. -/
def Forward.liftLoan (f : Forward) (src : Borrow) : Option Borrow :=
  (f.loan src.lender).map fun l => ⟨src.output, l⟩

variable {f : Forward} {caller callee : Body} {outer inner : Arguments}
  {mode : Effect} {claim : ParamPath} {p q : Place}

theorem Forward.bound_sound (checked : f.bound caller mode claim = true)
    (binds : f.Binds outer inner) :
    ∃ row ∈ caller.claims outer mode, row <+: claim.resolve inner := by
  simp only [Forward.bound, Option.any_eq_true, Bool.and_eq_true, List.any_eq_true,
    decide_eq_true_eq] at checked
  obtain ⟨w, hit, _, row, mem, eq, covered⟩ := checked
  refine ⟨row.resolve outer, List.mem_map.mpr ⟨row, mem, rfl⟩, ?_⟩
  simp only [ParamPath.resolve, eq, binds _ _ hit, List.append_assoc, List.prefix_append_right_inj]
  exact covered

/-- Every caller claim set is a valid bound for the corresponding callee
claims after substituting the same actual argument paths. -/
theorem Forward.covers (checked : f.effects caller callee = true)
    (binds : f.Binds outer inner) (kind : Effect) :
    Covers (caller.claims outer kind) (callee.claims inner kind) := by
  intro target hit
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp hit
  have all := List.all_eq_true.mp checked kind (by cases kind <;> simp)
  exact bound_sound (List.all_eq_true.mp all _ member) binds

/-- Find the original formal and the borrowed wire behind a successful
rebasing. In particular a scalar temporary can never supply the loan. -/
theorem Forward.rebased (got : f.rebase p = some q) :
    ∃ i w, p.root = .local i ∧ f.args[i]? = some w ∧ w.passing ≠ .scalar ∧
      q = ⟨.local w.input, w.place.steps ++ p.steps⟩ := by
  cases source : p.root with
  | temp | arena => simp [rebase, source] at got
  | «local» i =>
    cases found : f.args[i]? with
    | none => simp [rebase, source, found] at got
    | some w =>
      refine ⟨i, w, rfl, found, ?_⟩
      cases mode : w.passing <;> simp [rebase, source, found, mode] at got ⊢
      all_goals exact got.symm

/-- Lenders whose roots are formals have a meaning even if the body
acquired them through a temporary. -/
def Place.location (args : Arguments) (values : Indices) (place : Place) : Option Path :=
  match place.root with
  | .local i => some (args i ++ place.steps.map (Step.denote values))
  | .arena _ | .temp _ => none

/-- Rewriting a lender across a frame preserves its exact dynamic place,
including any indices deeper in the callee's path. -/
theorem Forward.same_place (binds : f.Binds outer inner)
    (got : f.rebase p = some q) (values : Indices) :
    q.location outer values = p.location inner values := by
  obtain ⟨i, w, root, found, _, rfl⟩ := rebased got
  simp [Place.location, root, binds i w found, Wire.place, Wire.path,
    Function.comp_def, Step.denote]

/-- The origin of a handle is interpreted in the original caller. Held
claims consult the external lender associated with an input path. -/
def Lender.location (args : Arguments) (held : Path → Path) (values : Indices) :
    Lender → Option Path
  | .storage p => p.location args values
  | .held p => (p.location args values).map held

theorem Forward.same_lender (binds : f.Binds outer inner)
    {src dst : Borrow} (got : f.liftLoan src = some dst)
    (held : Path → Path) (values : Indices) :
    dst.output = src.output ∧
    dst.lender.location outer held values = src.lender.location inner held values := by
  obtain ⟨path, l⟩ := src
  cases l <;> simp only [liftLoan, loan, Option.map_eq_some_iff] at got
  all_goals
    obtain ⟨_, ⟨q, step, rfl⟩, rfl⟩ := got
    simp only [Lender.location, same_place binds step, and_self]

end Blood.Compiler
