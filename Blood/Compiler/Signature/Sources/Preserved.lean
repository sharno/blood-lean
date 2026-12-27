import Blood.Compiler.Signature.Sources.Normalize

namespace Blood.Compiler.Signature.Sources
open Overlap (Key)

/-- Each constructor tests membership in exactly one partition. -/
def Belongs (g : Groups) : Origin → Prop
  | .storage p => p ∈ g.args.storage
  | .held p => p ∈ g.args.held
  | .typeSlot p => p ∈ g.slots
  | .callableEnv p => p ∈ g.captures
  | .scopedService s => s ∈ g.services
  | .copiedReadOnly => False

theorem belongs_add (a b : Groups) (x : Origin) :
    Belongs (a.add b) x ↔ Belongs a x ∨ Belongs b x := by
  cases x <;> simp [Groups.add, Origins.add, Belongs]

theorem belongs_one (x y : Origin) : Belongs (Groups.one x) y ↔ y = x ∧ y ≠ .copiedReadOnly := by
  cases x <;> cases y <;> simp [Groups.one, Groups.empty, Belongs]

theorem member (xs : List Origin) (x : Origin) : Belongs (Groups.collect xs) x ↔ x ∈ xs ∧ x ≠ .copiedReadOnly := by
  induction xs with
  | nil => cases x <;> simp [Groups.collect, Groups.empty, Belongs]
  | cons y ys ih => rw [Groups.collect, belongs_add, belongs_one, ih, List.mem_cons, or_and_right]

theorem emit_member (g : Groups) (x : Origin) : x ∈ g.emit ↔ Belongs g x := by
  have same := member g.emit x
  rw [Groups.roundtrip] at same
  exact ⟨fun h => same.mpr ⟨h, fun eq => g.marker_free (eq ▸ h)⟩, fun h => (same.mp h).1⟩

/-- Canonicalization factors through membership alone. It preserves
promoted descendants even when the two inputs have different multiplicities. -/
theorem canonical {xs ys : List Origin} (same : Equivalent xs ys) : normalize xs = normalize ys := by
  have h : ∀ x, Belongs (Groups.collect xs) x ↔ Belongs (Groups.collect ys) x :=
    fun x => (member xs x).trans ((and_congr_left' (same x)).trans (member ys x).symm)
  have args : (Groups.collect xs).args.clean = (Groups.collect ys).args.clean :=
    argument_congr (fun p => h (.storage p)) (fun p => h (.held p))
  have slots : Equivalent (Groups.collect xs).slots (Groups.collect ys).slots :=
    fun p => h (.typeSlot p)
  have captures : Equivalent (Groups.collect xs).captures (Groups.collect ys).captures :=
    fun p => h (.callableEnv p)
  have service : Equivalent (Groups.collect xs).services (Groups.collect ys).services :=
    fun s => h (.scopedService s)
  simp only [normalize, Groups.clean, args, normalize_congr .plain slots,
    normalize_congr .plain captures, services_congr service, same .copiedReadOnly]

/-- A pre-existing identical entry needs no new merge. -/
theorem duplicate {x : Origin} {xs : List Origin} (seen : x ∈ xs) :
    normalize (xs ++ [x]) = normalize xs := by
  apply canonical
  intro y
  rw [List.mem_append, List.mem_singleton]
  exact ⟨fun h => h.elim id (fun eq => eq.symm ▸ seen), Or.inl⟩

@[simp] theorem singleton (x : Origin) : normalize [x] = [x] := by
  cases x <;> simp [normalize, finish, Groups.collect, Groups.one, Groups.clean, Groups.emit,
    Origins.clean, services, order, dedup] <;> first | rfl | decide +kernel

/-- Representative obligations vary by the origin class. An original
storage path has both a covering storage entry and either its own
storage entry or a retained held representative. -/
def Preserved (xs : List Origin) (x : Origin) : Prop :=
  let g := Groups.collect xs
  match x with
  | .storage p => Includes .plain g.args.storage p ∧
      (p ∈ g.args.storage ∨ Includes .through g.args.held p)
  | .held p => Includes .through g.args.held p
  | .typeSlot p => Includes .plain g.slots p
  | .callableEnv p => Includes .plain g.captures p
  | .scopedService s => s ∈ g.services
  | .copiedReadOnly => .copiedReadOnly ∈ xs

theorem preserved {x : Origin} {xs : List Origin} (mem : x ∈ xs) :
    Preserved (normalize xs) x := by
  simp only [Preserved, collect_normalize]
  by_cases h : x = .copiedReadOnly
  · subst x
    exact (marker_normalize xs).mpr mem
  have entry := (member xs x).mpr ⟨mem, h⟩
  cases x with
  | storage p => exact ⟨(Origins.storage_ok _).covers p entry, Origins.retain entry⟩
  | held => exact Origins.forward entry
  | typeSlot p => exact (Compact.normalize_ok _ _).represents.covers p entry
  | callableEnv p => exact (Compact.normalize_ok _ _).represents.covers p entry
  | scopedService => exact mem_services.mpr entry
  | copiedReadOnly => contradiction

end Blood.Compiler.Signature.Sources
