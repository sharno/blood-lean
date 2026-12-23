import Blood.Compiler.Indices

/-! Concrete scalar memory. The ownership store is responsible for
initialization. Payloads in empty slots are inaccessible until overwritten.
A slice length belongs to the containing address, independently of which
register computes the subscript. -/
namespace Blood.Compiler

/-- A physical cell, after evaluating every index operand. -/
structure Address where
  /-- Root of the allocation. -/
  root : Root
  /-- Evaluated projections within the allocation. -/
  steps : List (Step Index)
deriving DecidableEq

/-- Resolve a syntactic place in the current register environment. -/
def Place.address (p : Place) (env : Indices) : Address :=
  ⟨p.root, p.steps.map (Step.evaluate env)⟩

private theorem project_agrees {b : Body} {parent a c : Nat} {x y : Step Nat}
    (same : x.eraseIndex = y.eraseIndex)
    (left : b.project parent x = some a) (right : b.project parent y = some c) : a = c := by
  cases x <;> cases y <;> simp [Step.eraseIndex, Step.element] at same
  all_goals subst_vars
  all_goals try exact Option.some.inj (left.symm.trans right)
  simp [Body.project, Option.bind_eq_some_iff] at left right
  grind

private theorem descend_agrees {b : Body} {root a c : Nat} {xs ys : List (Step Nat)}
    (same : xs.map Step.eraseIndex = ys.map Step.eraseIndex)
    (left : xs.foldlM b.project root = some a) (right : ys.foldlM b.project root = some c) :
    a = c := by
  induction xs generalizing root ys with
  | nil =>
    simp at same
    subst ys
    exact Option.some.inj (left.symm.trans right)
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp at same
      rw [List.foldlM_cons] at left right
      obtain ⟨u, hu, rest⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨v, hv, tail⟩ := Option.bind_eq_some_iff.mp right
      have eq := project_agrees same.1 hu hv
      subst v
      exact ih same.2 rest tail

/-- Two registers can address the same element. Successful type resolution
must then agree, even if the two registers have different ordinals. -/
theorem address_type {b : Body} {p q : Place} {xs ys : Indices} {a c : Ty}
    (same : p.address xs = q.address ys)
    (left : b.typeOf p = some a) (right : b.typeOf q = some c) : a = c := by
  simp only [Place.address, Address.mk.injEq] at same
  have steps := congrArg (List.map Step.eraseIndex) same.2
  simp only [erase_evaluation] at steps
  obtain ⟨u, pu, ta⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨v, qv, tc⟩ := Option.bind_eq_some_iff.mp right
  unfold Body.typeId at pu qv
  rw [same.1] at pu
  obtain ⟨r, pr, path⟩ := Option.bind_eq_some_iff.mp pu
  obtain ⟨s, qs, way⟩ := Option.bind_eq_some_iff.mp qv
  have eq := Option.some.inj (pr.symm.trans qs)
  subst s
  have idEq := descend_agrees steps path way
  subst v
  exact Option.some.inj (ta.symm.trans tc)

/-- The unsigned representation allowed by each scalar type. -/
def Ty.fits (ty : Ty) (n : Nat) : Prop :=
  match ty with
  | .unit => n = 0
  | .bool => n ≤ 1
  | .int false 64 => n < 2^64
  | .int .. | .text | .never | .view _ | .mut _ | .named .. | .array .. | .slice _ |
    .closure .. |
    .float _ | .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => False

/-- Scalar payloads for the locations whose occupancy is tracked in the
ownership store. Slice lengths stay fixed throughout this fragment. -/
structure Memory where
  /-- Numeric representation, including encoded booleans and unit. -/
  value : Address → Nat
  /-- Number of accessible elements in each slice. -/
  length : Address → Nat

/-- The independent payload invariant for the whole address space. -/
def Memory.Typed (m : Memory) (b : Body) : Prop :=
  ∀ p : Place, ∀ ty : Ty, b.typeOf p = some ty → ty.bits = true →
    ∀ env, ty.fits (m.value (p.address env))

/-- The scalar invariant is inhabited for every body and every length table. -/
theorem cleared_typed (b : Body) (lengths : Address → Nat) :
    (Memory.mk (fun _ => 0) lengths).Typed b := by
  intro p ty _ bits env
  unfold Ty.bits at bits
  split at bits <;> first | contradiction | simp [Ty.fits]

/-- A temporary has no projections and can be read without a recursive
lookup of its own index. -/
def Memory.reg (m : Memory) (i : Nat) : Nat :=
  m.value ⟨.temp i, []⟩

/-- Assign the current address. Later re-evaluation may choose another one. -/
def Memory.write (m : Memory) (p : Place) (n : Nat) : Memory :=
  ⟨fun a => if a = p.address m.reg then n else m.value a, m.length⟩

variable {m : Memory} {b : Body} {p : Place} {ty : Ty} {n : Nat}

theorem Memory.Typed.write (valid : m.Typed b) (atType : b.typeOf p = some ty)
    (fits : ty.fits n) : (m.write p n).Typed b := by
  intro q t h bits env
  simp only [Memory.write]
  split
  · rename_i eq
    rw [address_type eq h atType]
    exact fits
  · exact valid q t h bits env

theorem Memory.write_here (m : Memory) (p : Place) (n : Nat) :
    (m.write p n).value (p.address m.reg) = n := by simp [write]

theorem Memory.write_elsewhere {a : Address} (apart : a ≠ p.address m.reg) :
    (m.write p n).value a = m.value a := by simp [write, apart]

/-- Check a bound at each subscript before descending to its element. -/
def Memory.check (m : Memory) (root : Root) (path : List (Step Index)) :
    List (Step Index) → Bool
  | [] => true
  | s :: rest =>
    (match s with
    | .index i => decide (i.position < m.length ⟨root, path⟩)
    | .field _ | .unionField _ | .payload .. | .deref => true) &&
    m.check root (path ++ [s]) rest

/-- Every index is compared with the length at its own parent. -/
def Memory.inBounds (m : Memory) (p : Place) : Bool :=
  m.check p.root [] (p.address m.reg).steps

private theorem check_append (m : Memory) (r : Root) (pre xs ys : List (Step Index)) :
    m.check r pre (xs ++ ys) =
      (m.check r pre xs && m.check r (pre ++ xs) ys) := by
  induction xs generalizing pre with
  | nil => simp [Memory.check]
  | cons s xs ih => simp [Memory.check, ih, Bool.and_assoc]

/-- A successful check justifies *every* array or slice projection,
including a subscript under another subscript. -/
theorem Memory.index_bound (ok : m.inBounds p = true)
    {xs ys : List (Step Index)} {i : Index}
    (atIndex : (p.address m.reg).steps = xs ++ .index i :: ys) :
    i.position < m.length ⟨p.root, xs⟩ := by
  simp only [inBounds, atIndex, check_append, Memory.check, Bool.and_eq_true, List.nil_append,
    decide_eq_true_eq] at ok
  exact ok.2.1

end Blood.Compiler
