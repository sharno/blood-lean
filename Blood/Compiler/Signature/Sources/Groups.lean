import Blood.Compiler.Signature.Sources.Services

namespace Blood.Compiler.Signature.Sources
open Overlap (Key)

/-- All six variants of blood.OriginSource. The order of these
constructors is independent of the normalization order. -/
inductive Origin where
  /-- Storage at a formal argument path. -/
  | storage (path : ParamPath)
  /-- An open type slot, indexed by its slot number. -/
  | typeSlot (path : ParamPath)
  /-- A capture in the argument's callable environment. -/
  | callableEnv (path : ParamPath)
  /-- A u16 service identifier. -/
  | scopedService (slot : Service)
  /-- A reference already carried by an argument. -/
  | held (path : ParamPath)
  /-- A read-only bound on a copied value. -/
  | copiedReadOnly
deriving DecidableEq

/-- The exported monomorphic arguments are the storage and held cases. -/
def embed : Source → Origin
  | .storage input steps => .storage ⟨input, steps⟩
  | .held input steps => .held ⟨input, steps⟩

/-- The five partitions maintained in the compiler's merge routine. -/
structure Groups where
  /-- Argument storage and forwarded references. -/
  args : Origins
  /-- Open type slots. -/
  slots : List ParamPath
  /-- Callable captures. -/
  captures : List ParamPath
  /-- Scoped services. -/
  services : List Service

namespace Groups

/-- The empty set of accumulators. -/
def empty : Groups := ⟨⟨[], []⟩, [], [], []⟩

/-- Concatenate batches in discovery order within each partition. -/
def add (a b : Groups) : Groups :=
  ⟨a.args.add b.args, a.slots ++ b.slots, a.captures ++ b.captures, a.services ++ b.services⟩

/-- The marker is tested once on the input rows, outside the five buffers. -/
def one : Origin → Groups
  | .storage p => ⟨⟨[p], []⟩, [], [], []⟩
  | .held p => ⟨⟨[], [p]⟩, [], [], []⟩
  | .typeSlot p => ⟨⟨[], []⟩, [p], [], []⟩
  | .callableEnv p => ⟨⟨[], []⟩, [], [p], []⟩
  | .scopedService s => ⟨⟨[], []⟩, [], [], [s]⟩
  | .copiedReadOnly => empty

/-- The classification step keeps each non-marker occurrence. -/
def collect : List Origin → Groups
  | [] => empty
  | x :: xs => (one x).add (collect xs)

/-- Number of accumulated values. -/
def size (a : Groups) :=
  a.args.storage.length + a.args.held.length + a.slots.length + a.captures.length +
    a.services.length

/-- Serialization order of the canonical row. Held is emitted second. -/
def emit (a : Groups) :=
  a.args.storage.map Origin.storage ++ a.args.held.map Origin.held ++
  a.slots.map Origin.typeSlot ++ a.captures.map Origin.callableEnv ++
  a.services.map Origin.scopedService

@[simp] theorem empty_add (a : Groups) : empty.add a = a := by
  simp [empty, add, Origins.add]

@[simp] theorem add_empty (a : Groups) : a.add empty = a := by
  simp [empty, add, Origins.add]

theorem add_assoc (a b c : Groups) : (a.add b).add c = a.add (b.add c) := by
  simp [add, Origins.add]

@[simp] theorem size_add (a b : Groups) : (a.add b).size = a.size + b.size := by
  simp [add, size, Origins.add]
  omega

theorem size_one (o : Origin) : (one o).size ≤ 1 := by cases o <;> simp [one, empty, size]

/-- The capacity excludes the marker. Even its final push fits in the original bound. -/
theorem size_with_marker (xs : List Origin) :
    (collect xs).size + (if .copiedReadOnly ∈ xs then 1 else 0) ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have slot := size_one x
    rw [collect, size_add, List.length_cons]
    by_cases h : x = .copiedReadOnly
    · subst x
      simp only [one, size, empty, List.length_nil, Nat.zero_add,
        List.mem_cons, true_or, ite_true] at *
      omega
    · simp only [List.mem_cons, Ne.symm h, false_or]
      omega

theorem size_collect (xs : List Origin) : (collect xs).size ≤ xs.length :=
  Nat.le_trans (Nat.le_add_right _ _) (size_with_marker xs)

@[simp] theorem marker_free (g : Groups) : Origin.copiedReadOnly ∉ g.emit := by
  simp [emit]

@[simp] theorem emit_length (a : Groups) : a.emit.length = a.size := by
  simp [emit, size, Nat.add_assoc]

theorem collect_append (xs ys : List Origin) :
    collect (xs ++ ys) = (collect xs).add (collect ys) := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih => simp [collect, ih, add_assoc]

theorem collect_storage (xs : List ParamPath) :
    collect (xs.map Origin.storage) = ⟨⟨xs, []⟩, [], [], []⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.map_cons, collect, ih]; rfl

theorem collect_held (xs : List ParamPath) :
    collect (xs.map Origin.held) = ⟨⟨[], xs⟩, [], [], []⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.map_cons, collect, ih]; rfl

theorem collect_slots (xs : List ParamPath) :
    collect (xs.map Origin.typeSlot) = ⟨⟨[], []⟩, xs, [], []⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.map_cons, collect, ih]; rfl

theorem collect_captures (xs : List ParamPath) :
    collect (xs.map Origin.callableEnv) = ⟨⟨[], []⟩, [], xs, []⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.map_cons, collect, ih]; rfl

theorem collect_services (xs : List Service) :
    collect (xs.map Origin.scopedService) = ⟨⟨[], []⟩, [], [], xs⟩ := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.map_cons, collect, ih]; rfl

@[simp] theorem roundtrip (a : Groups) : collect a.emit = a := by
  simp [emit, collect_append, collect_storage, collect_held, collect_slots,
    collect_captures, collect_services, add, Origins.add]

theorem collect_embed (xs : List Source) :
    collect (xs.map embed) = ⟨Origins.collect xs, [], [], []⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, collect, ih]
    cases x <;> rfl

end Groups

end Blood.Compiler.Signature.Sources
