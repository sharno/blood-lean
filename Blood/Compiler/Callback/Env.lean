import Blood.Compiler.Callback.Decode

/-! Relate the renumbered inner graph to the original enclosing memory.
In particular a permuted capture list is not a prefix of the outer frame. -/
namespace Blood.Compiler.Callback

/-- A source formal exists, is borrowed for reading and has a scalar type. -/
def formal (owner : Body) (i : Nat) : Option Ty := do
  let .view ← owner.binders[i]? | none
  let ty ← owner.typeOf (slot i)
  if ty.bits then return ty else none

/-- The callback receives the preceding result or the same captured value
as on the first invocation. -/
def Input.type (owner : Body) : Input → Option Ty
  | .capture i => formal owner i
  | .argument => some (.int false 64)

/-- Check each renumbered formal against its actual operand. -/
def Plan.wired (p : Plan) (owner : Body) : Bool :=
  formal owner p.first == some (.int false 64) &&
  p.body.types[p.body.result]? == some (.int false 64) &&
  p.body.binders == List.replicate p.inputs.length .view &&
  (List.range p.inputs.length).all fun i =>
    (p.inputs[i]?).any fun input => (input.type owner).any fun ty =>
      p.body.typeOf (slot i) == some ty

/-- A direct read from the origin frame. -/
def localValue (m : Memory) (i : Nat) : Nat := m.value ⟨.local i, []⟩

/-- The enclosing memory is immutable during these shared calls. -/
def Input.load (m : Memory) (arg : Nat) : Input → Nat
  | .capture i => localValue m i
  | .argument => arg

/-- Supply initial scalar payloads. Uninitialized slots are guarded by
the independent ownership store, so zeroing them gives no read authority. -/
def Plan.frame (p : Plan) (m : Memory) (arg : Nat) : Memory where
  value a := match a.root, a.steps with
    | .local i, [] => ((p.inputs[i]?).map (Input.load m arg)).getD 0
    | .local _, _ :: _ | .temp _, _ | .arena _, _ => 0
  length _ := 0

variable {p : Plan} {owner : Body} {m : Memory} {i k n : Nat} {ty : Ty}

/-- Capture number `k` observes the actual enclosing formal at that
position in the compiler's capture list, even for equal-typed captures. -/
theorem capture_value (found : p.captures[k]? = some i) (m : Memory) (n : Nat) :
    localValue (p.frame m n) k = localValue m i := by
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  simp [localValue, Plan.frame, Plan.inputs, List.getElem?_append_left (by simpa using lt :
    k < (p.captures.map Input.capture).length), found, Input.load]

theorem argument_value (p : Plan) (m : Memory) (n : Nat) :
    localValue (p.frame m n) p.captures.length = n := by
  simp [localValue, Plan.frame, Plan.inputs, Input.load]

theorem formal_value (valid : m.Typed owner) (h : formal owner i = some ty) :
    ty.fits (localValue m i) := by
  unfold formal at h
  cases mode : owner.binders[i]? with
  | none => simp [mode] at h
  | some binder =>
    cases binder <;> simp only [mode, Option.bind_eq_bind, Option.bind_some] at h <;>
      try contradiction
    cases resolved : owner.typeOf (slot i) with
    | none => simp [resolved] at h
    | some t =>
      simp only [resolved, Option.bind_some] at h
      split at h <;> try contradiction
      rename_i bits
      cases h
      exact valid (slot i) _ resolved bits m.reg

theorem first_value (valid : m.Typed owner) (wires : p.wired owner = true) :
    (Ty.int false 64).fits (localValue m p.first) := by
  simp only [Plan.wired, Bool.and_eq_true, beq_iff_eq] at wires
  exact formal_value valid wires.1.1.1

private theorem input_value {input : Input} (valid : m.Typed owner)
    (arg : (Ty.int false 64).fits n) (typed : input.type owner = some ty) :
    ty.fits (input.load m n) := by
  cases input with
  | capture => exact formal_value valid typed
  | argument =>
    cases typed
    exact arg

theorem wired_input {input : Input} (wires : p.wired owner = true)
    (found : p.inputs[i]? = some input) :
    ∃ target, input.type owner = some target ∧ p.body.typeOf (slot i) = some target := by
  simp only [Plan.wired, Bool.and_eq_true, List.all_eq_true] at wires
  have h := wires.2 i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).choose)
  cases eq : input.type owner with
  | none => simp [found, eq] at h
  | some t => exact ⟨t, rfl, by simpa [found, eq] using h⟩

theorem frame_typed (valid : m.Typed owner) (wires : p.wired owner = true)
    (arg : (Ty.int false 64).fits n) : (p.frame m n).Typed p.body := by
  rintro ⟨root, path⟩ t typed bits env
  have zero := cleared_typed p.body (fun _ => 0) _ t typed bits env
  cases root with
  | temp | arena => exact zero
  | «local» j =>
    cases path with
    | cons => exact zero
    | nil =>
      change t.fits (((p.inputs[j]?).map (Input.load m n)).getD 0)
      cases found : p.inputs[j]? with
      | none => exact zero
      | some input =>
        obtain ⟨target, ht, eq⟩ := wired_input wires found
        cases typed.symm.trans eq
        exact input_value valid arg ht

end Blood.Compiler.Callback
