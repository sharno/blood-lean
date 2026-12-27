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
  | .int .. | .view _ | .mut _ | .slice _ | .array .. | .text | .named .. | .never |
    .closure .. |
    .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false

/-- Owned values in this fragment require explicit transfers. -/
def Ty.resource : Ty → Bool
  | .text | .named .. | .array .. => true
  | .unit | .bool | .never | .int .. | .slice _ | .view _ | .mut _ | .closure .. |
    .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false

/-- Scalar and shared string operands in the synchronous callback fragment. -/
def Body.callbackType (b : Body) (i : Nat) : Bool :=
  b.types[i]?.any fun ty => match ty with
    | .view elem => b.types[elem]? == some .text
    | .unit | .bool | .never | .int .. | .slice _ | .mut _ | .array .. | .named .. |
      .text | .closure .. |
      .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => ty.bits

/-- Restrict type nodes to the supported arities and direct references.
A view's element must already have a concrete definition. -/
def Body.supports (b : Body) : Ty → Bool
  | .unit | .bool | .int false 64 | .text | .never => true
  | .view elem => b.types[elem]?.any fun t => t.bits || t.resource
  | .array _ elem | .slice elem => b.types[elem]?.isSome
  | .named (_ :: _) false [] => true
  | .closure params result forwards =>
    !forwards && b.callbackType result &&
      params.all fun (mode, i) => mode == .view && b.callbackType i
  | .int .. | .named .. | .mut _ |
    .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false

/-- Resolve a direct field or a slice index. The index must be an unsigned
64-bit temporary. Its value is allowed to vary on every evaluation. -/
def Body.project (b : Body) (parent : Nat) (s : Step Nat) : Option Nat :=
  match s with
  | .field _ =>
    (b.projections.find? fun p => p.parent == parent && p.step == s).map Projection.child
  | .index t => do
    let .slice elem ← b.types[parent]? | none
    let indexTy ← b.temps[t]?
    if b.types[indexTy]? == some (.int false 64) then some elem else none
  | .deref | .payload .. | .unionField _ => none

/-- A conflicting type for the same field is never resolved by row order. -/
def Body.projectionOK (b : Body) (p : Projection) : Bool :=
  (b.types[p.parent]?).any (fun t => match t with
    | .named .. => match p.step with
      | .field _ => true
      | .index _ | .deref | .payload .. | .unionField _ => false
    | .slice _ => match p.step with
      | .index _ => true
      | .field _ | .deref | .payload .. | .unionField _ => false
    | .unit | .never | .bool | .int .. | .text | .array .. | .view _ | .mut _ | .closure .. |
      .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false) &&
  b.types[p.child]?.isSome && b.project p.parent p.step == some p.child

/-- Look up the base type before projecting any fields. -/
def Body.rootType (b : Body) : Root → Option Nat
  | .local i => b.locals[i]?
  | .temp i => b.temps[i]?
  | .arena _ => none

/-- Compute a place's type ID from its base slot and field chain. -/
def Body.typeId (b : Body) (p : Place) : Option Nat :=
  (b.rootType p.root).bind (p.steps.foldlM b.project)

/-- Resolve a place to its declared type. -/
def Body.typeOf (b : Body) (p : Place) : Option Ty :=
  (b.typeId p).bind (b.types[·]?)

/-- An indexed slot stands for every possible value of the index. It cannot
serve as a unique owner or support an exclusive transfer in this pass. -/
def Place.indexed (p : Place) : Bool :=
  p.steps.any fun s => match s with
  | .index _ => true
  | .field _ | .deref | .payload .. | .unionField _ => false

/-- Copying a shared handle forwards the lender. It cannot create an
independent owner, even when two subscripts name the same element. -/
def Ty.copyable (ty : Ty) : Bool :=
  ty.bits || (match ty with
    | .view _ => true
    | .unit | .never | .bool | .int .. | .text | .array .. | .slice _ | .named .. | .mut _ |
      .closure .. |
      .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false)

/-- A check on the resolved release, independent of liveness and occupancy. -/
def Site.permits (s : Site) (ty : Ty) : Bool :=
  match s.how, s.release with
  | .value, .copy | .copy, .copy => ty.copyable
  | .value, .take | .move, .take => !s.place.indexed
  | .view, .read | .value, .read => !s.place.indexed
  | .mut, _ | .move, _ | .copy, _ | .view, _ | .value, .dropAfter => false

/-- Comparisons produce booleans. Other operations preserve the operand type. -/
def Binary.output : Binary → Ty
  | .eq | .ne | .lt | .le | .gt | .ge => .bool
  | .add | .sub | .mul | .div | .rem | .shl | .shr | .bitAnd | .bitOr | .bitXor => .int false 64

/-- The scalar operation's input and output types. -/
def Body.scalarOK (b : Body) (out : Ty) (op : Scalar) (args : List Arg) : Bool :=
  match op, args with
  | .bits n, [] =>
    match out with
    | .unit => n == 0
    | .bool => decide (n ≤ 1)
    | .int false 64 => decide (n < 2^64)
    | .never | .int .. | .text | .named .. | .array .. | .slice _ | .view _ | .mut _ |
      .closure .. |
      .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => false
  | .binary kind, [.temp a, .temp c] =>
    out == kind.output && b.typeOf (temp a) == some (.int false 64) &&
      b.typeOf (temp c) == some (.int false 64)
  | .text, _ | .bits _, _ | .binary _, _ => false

/-- Text primitives accept either owned text or a single shared view.
Slicing a view retains its original element type and lender. -/
def Body.textElement (b : Body) (t : Nat) : Option Nat := do
  let id ← b.temps[t]?
  match ← b.types[id]? with
  | .text => return id
  | .view elem => if b.types[elem]? == some .text then some elem else none
  | .unit | .never | .bool | .int .. | .named .. | .array .. | .slice _ | .mut _ |
    .closure .. |
    .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => none

/-- Primitive signatures supported by the view fragment. -/
def Body.intrinsicOK (b : Body) (out : Ty) (op : Intrinsic) (args : List Arg) : Bool :=
  match op, args with
  | .lend, [.site s] =>
    !s.place.indexed && s.how == .view && s.release == .read &&
      (b.typeId s.place).any (fun id => out == .view id)
  | .len, [.temp t] => (b.textElement t).isSome && out == .int false 64
  | .slice, [.temp t, .temp lo, .temp hi] =>
    b.typeOf (temp lo) == some (.int false 64) && b.typeOf (temp hi) == some (.int false 64) &&
    (b.textElement t).any (fun id => out == .view id)
  | .regionSlice, [.temp n, .temp init] =>
    b.typeOf (temp n) == some (.int false 64) &&
      (b.temps[init]?).any fun elem => out == .slice elem && (b.types[elem]?).any Ty.bits
  | .lend, _ | .len, _ | .slice, _ | .borrow, _ | .regionSlice, _ |
    .unwindBegin, _ | .unwindEnd, _ | .releaseText, _ => false

/-- Each operand must be a shared view. A record carries the declared field
types translated into this body's table. Arrays supply a length and element. -/
def Body.packOK (b : Body) (shape : Shape) (dst : Nat) (parts : List Nat) : Bool :=
  let views := parts.all fun i => match b.typeOf (temp i) with
    | some (.view _) => true
    | none | some .unit | some .never | some .bool | some (.int ..) | some .text |
      some (.named ..) | some (.array ..) | some (.slice _) | some (.mut _) | some (.closure ..) |
      some (.float _) | some (.param _) | some (.tuple _) | some (.simd ..) |
      some (.buf _) | some (.fn ..) | some (.variant ..) | some (.infer _) => false
  match shape, b.typeOf (temp dst) with
  | .record id fields, some (.named ..) =>
    views && b.temps[dst]? == some id && parts.mapM (b.temps[·]?) == some fields
  | .array, some (.array n elem) =>
    views && parts.length == n && parts.all (fun i => b.temps[i]? == some elem)
  | .record .., _ | .array, _ => false

/-- Static operand and result typing of a supported instruction. -/
def Body.opOK (b : Body) : Op → Bool
  | .read dst site =>
    (b.typeOf site.place).any fun ty => site.permits ty && b.typeOf (temp dst) == some ty
  | .fill dst src =>
    (b.typeOf dst).any fun ty => (!dst.indexed || ty.bits) && b.typeOf (temp src) == some ty
  | .make dst shape parts => b.packOK shape dst parts
  | .scopeEnd ids => ids.all fun i => decide (b.binders.length ≤ i ∧ i < b.locals.length)
  | .pure dst op args _ => (b.typeOf (temp dst)).any fun out => b.scalarOK out op args
  | .intrinsic dst kind args => (b.typeOf (temp dst)).any fun out => b.intrinsicOK out kind args
  | .enter _ | .leave _ => true
  | .call .. | .bind .. | .closure .. | .invoke .. => false

/-- Failure row zero is reserved for a successful result. -/
def Body.errorType (b : Body) : Nat → Option Ty
  | 0 => none
  | n + 1 => b.errors[n]?.map fun path => .named path false []

/-- Branches require booleans. A return or raise must match its row. -/
def Body.termOK (b : Body) : Term → Bool
  | .jump _ | .trap => true
  | .branch cond _ _ => b.typeOf (temp cond) == some .bool
  | .ret result => b.temps[result]? == some b.result
  | .raise row t => (b.errorType row).any fun ty => b.typeOf (temp t) == some ty
  | .unreachable => false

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

/-- Every raise names a declared failure and a payload of its exact type. -/
theorem typed_raise (ok : b.typed = true) (found : b.blocks[i]? = some block)
    {row t : Nat} (endAt : block.term = .raise row t) :
    ∃ n path, row = n + 1 ∧ b.errors[n]? = some path ∧
      b.typeOf (temp t) = some (.named path false []) := by
  have h := (typed_block ok found).2
  cases row with
  | zero => simp [endAt, Body.termOK, Body.errorType] at h
  | succ n =>
    simp [endAt, Body.termOK, Body.errorType, Option.any_eq_true] at h
    obtain ⟨_, ⟨path, declared, rfl⟩, value⟩ := h
    exact ⟨n, path, rfl, declared, value⟩

private theorem map_fields {parts fields : List Nat}
    (ok : parts.mapM (b.temps[·]?) = some fields) :
    parts.length = fields.length ∧
    ∀ n part : Nat, parts[n]? = some part → ∃ ty, fields[n]? = some ty ∧ b.temps[part]? = some ty := by
  induction parts generalizing fields with
  | nil =>
    have h : [] = fields := Option.some.inj ok
    subst fields
    simp
  | cons head rest ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨ty, atHead, restOk⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, atRest, result⟩ := Option.bind_eq_some_iff.mp restOk
    have h : ty :: tail = fields := Option.some.inj result
    subst fields
    have tailOK := ih atRest
    refine ⟨by simp [tailOK.1], ?_⟩
    intro n part atPart
    cases n with
    | zero =>
      simp at atPart
      exact ⟨ty, rfl, atPart ▸ atHead⟩
    | succ n => exact tailOK.2 n part atPart

/-- A record constructor cannot truncate the declaration or assign a view to
the wrong field type. The type indices are compared in the same body table. -/
theorem typed_record (ok : b.typed = true) (found : b.blocks[i]? = some block)
    {dst decl : Nat} {parts fields : List Nat}
    (made : Op.make dst (.record decl fields) parts ∈ block.ops) :
    b.temps[dst]? = some decl ∧ parts.length = fields.length ∧
    ∀ n part : Nat, parts[n]? = some part → ∃ ty, fields[n]? = some ty ∧ b.temps[part]? = some ty := by
  have h := (typed_block ok found).1 _ made
  cases result : b.typeOf (temp dst) with
  | none => simp [Body.opOK, Body.packOK, result] at h
  | some ty =>
    cases ty <;> simp [Body.opOK, Body.packOK, result] at h
    exact ⟨h.1.2, map_fields h.2⟩

end Blood.Compiler
