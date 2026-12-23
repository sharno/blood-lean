import Blood.Compiler.Control
import Blood.Compiler.Effects

/-! A decidable typing pass for a first fragment of the exported IR. Only
direct record projections, scalar operations, transfers, shared borrows
and structured control are admitted. Register initialization and lifetime
obligations are separate flow-sensitive checks. -/
namespace Blood.Compiler

/-- A temporary as an unprojected place. -/
def temp (id : Nat) : Place := ⟨.temp id, []⟩

/-- A local as an unprojected place. -/
def slot (id : Nat) : Place := ⟨.local id, []⟩

/-- Only the scalar types modelled by this checker have implicit bit copies. -/
def Ty.bits : Ty → Bool
  | .unit | .bool | .int false 64 => true
  | .int .. | .view _ | .mut _ | .slice _ | .text | .named .. | .never => false

/-- Owned values in this fragment require explicit transfers. -/
def Ty.resource : Ty → Bool
  | .text | .named .. => true
  | .unit | .bool | .never | .int .. | .slice _ | .view _ | .mut _ => false

/-- Restrict type nodes to the supported arities and direct references.
A view's element must already have a concrete definition. -/
def Body.supports (b : Body) : Ty → Bool
  | .unit | .bool | .int false 64 | .text | .never => true
  | .view elem => b.types[elem]?.any fun t => t.bits || t.resource
  | .named (_ :: _) false [] => true
  | .int .. | .named .. | .slice _ | .mut _ => false

/-- Resolve a direct field in the compiler's projection table. -/
def Body.project (b : Body) (parent : Nat) (s : Step Nat) : Option Nat :=
  match s with
  | .field _ =>
    (b.projections.find? fun p => p.parent == parent && p.step == s).map Projection.child
  | .deref | .index _ | .payload .. | .unionField _ => none

/-- A conflicting type for the same field is never resolved by row order. -/
def Body.projectionOK (b : Body) (p : Projection) : Bool :=
  (b.types[p.parent]?).any (fun t => match t with
    | .named .. => true
    | .unit | .never | .bool | .int .. | .text | .slice _ | .view _ | .mut _ => false) &&
  b.types[p.child]?.isSome && b.project p.parent p.step == some p.child

/-- Compute a place's type ID from its base slot and field chain. -/
def Body.typeId (b : Body) (p : Place) : Option Nat := do
  let root ← match p.root with
    | .local i => b.locals[i]?
    | .temp i => b.temps[i]?
    | .arena _ => none
  p.steps.foldlM b.project root

/-- Resolve a place to its declared type. -/
def Body.typeOf (b : Body) (p : Place) : Option Ty :=
  (b.typeId p).bind (b.types[·]?)

/-- A check on the resolved release, independent of liveness and occupancy. -/
def Site.permits (s : Site) (ty : Ty) : Bool :=
  match s.how, s.release with
  | .value, .copy | .copy, .copy => ty.bits || (match ty with
    | .view _ => true
    | .unit | .never | .bool | .int .. | .text | .slice _ | .named .. | .mut _ => false)
  | .value, .take | .move, .take => true
  | .view, .read | .value, .read => true
  | .mut, _ | .move, _ | .copy, _ | .view, _ | .value, .dropAfter => false

/-- The scalar operation's input and output types. -/
def Body.scalarOK (b : Body) (out : Ty) (op : Scalar) (args : List Arg) : Bool :=
  match op, args with
  | .bits n, [] =>
    match out with
    | .unit => n == 0
    | .bool => decide (n ≤ 1)
    | .int false 64 => decide (n < 2^64)
    | .never | .int .. | .text | .named .. | .slice _ | .view _ | .mut _ => false
  | .add, [.temp a, .temp c] | .sub, [.temp a, .temp c] =>
    out == .int false 64 && b.typeOf (temp a) == some out && b.typeOf (temp c) == some out
  | .text, _ | .bits _, _ | .add, _ | .sub, _ => false

/-- Primitive signatures supported by the view fragment. -/
def Body.intrinsicOK (b : Body) (out : Ty) (op : Intrinsic) (args : List Arg) : Bool :=
  match op, args with
  | .lend, [.site s] =>
    s.how == .view && s.release == .read && (b.typeId s.place).any (fun id => out == .view id)
  | .len, [.temp t] => b.typeOf (temp t) == some .text && out == .int false 64
  | .slice, [.temp t, .temp lo, .temp hi] =>
    b.typeOf (temp t) == some .text && b.typeOf (temp lo) == some (.int false 64) &&
    b.typeOf (temp hi) == some (.int false 64) &&
    (b.typeId (temp t)).any (fun id => out == .view id)
  | .lend, _ | .len, _ | .slice, _ | .borrow, _ => false

/-- Static operand and result typing of a supported instruction. -/
def Body.opOK (b : Body) : Op → Bool
  | .read dst site =>
    (b.typeOf site.place).any fun ty => site.permits ty && b.typeOf (temp dst) == some ty
  | .fill dst src => (b.typeOf dst).any fun ty => b.typeOf (temp src) == some ty
  | .scopeEnd ids => ids.all fun i => decide (b.binders.length ≤ i ∧ i < b.locals.length)
  | .pure dst op args _ => (b.typeOf (temp dst)).any fun out => b.scalarOK out op args
  | .intrinsic dst kind args => (b.typeOf (temp dst)).any fun out => b.intrinsicOK out kind args
  | .bind .. | .enter _ | .leave _ => false

/-- Branch conditions must be booleans. A return must match its declaration. -/
def Body.termOK (b : Body) : Term → Bool
  | .jump _ | .trap => true
  | .branch cond _ _ => b.typeOf (temp cond) == some .bool
  | .ret result => b.temps[result]? == some b.result
  | .raise .. | .unreachable => false

/-- Validate graph indices and operand types before the data-flow pass. -/
def Body.typed (b : Body) : Bool :=
  b.routed && b.checkEffects &&
  b.types.all b.supports && b.projections.all b.projectionOK &&
  (b.result :: b.locals ++ b.temps).all (fun id => decide (id < b.types.length)) &&
  b.blocks.all fun block => block.ops.all b.opOK && b.termOK block.term

variable {b : Body} {i : Nat} {block : Block}

/-- The static derivation provides types for all operations at an actual ordinal. -/
theorem typed_block (ok : b.typed = true) (found : b.blocks[i]? = some block) :
    (∀ op ∈ block.ops, b.opOK op = true) ∧ b.termOK block.term = true := by
  simp only [Body.typed, Bool.and_eq_true, List.all_eq_true] at ok
  exact ok.2 _ (List.mem_of_getElem? found)

/-- Every real return in a typed graph names a declared register of result type. -/
theorem typed_return (ok : b.typed = true) (found : b.blocks[i]? = some block)
    {result : Nat} (ends : block.term = .ret result) :
    b.temps[result]? = some b.result ∧ b.result < b.types.length := by
  have h := (typed_block ok found).2
  simp [ends, Body.termOK] at h
  simp only [Body.typed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨h, ok.1.2 _ (by simp)⟩

end Blood.Compiler
