import Blood.Compiler.Signature.Sources.Groups

namespace Blood.Compiler.Signature.Sources
open Overlap (Key)

/-- Two argument collections represent the same rows independently
of order and multiplicity. -/
def Equivalent {α : Type} (xs ys : List α) := ∀ x, x ∈ xs ↔ x ∈ ys

theorem normalize_congr {xs ys : List ParamPath} (m : Mode) (same : Equivalent xs ys) :
    (Compact.normalize m xs).kept = (Compact.normalize m ys).kept := by
  have a := Compact.normalize_ok m xs
  have b := Compact.normalize_ok m ys
  apply a.canonical.unique b.canonical
  intro p
  rw [a.represents.iff_includes, b.represents.iff_includes]
  simp only [Includes, same _]

theorem normalize_append (m : Mode) (xs ys : List ParamPath) :
    (Compact.normalize m ((Compact.normalize m xs).kept ++ ys)).kept =
      (Compact.normalize m (xs ++ ys)).kept := by
  apply (Compact.normalize_ok _ _).canonical.unique (Compact.normalize_ok _ _).canonical
  intro p
  rw [(Compact.normalize_ok _ _).represents.iff_includes,
    (Compact.normalize_ok _ _).represents.iff_includes, includes_append, includes_append,
    (Compact.normalize_ok _ _).represents.iff_includes]

theorem argument_congr {a b : Origins} (own : Equivalent a.storage b.storage)
    (loans : Equivalent a.held b.held) : a.clean = b.clean := by
  have stores : a.clean.storage = b.clean.storage := normalize_congr .plain own
  have forwarded : a.clean.held = b.clean.held := by
    apply (Origins.normal _).held.unique (Origins.normal _).held
    intro p
    rw [Origins.held_iff, Origins.held_iff, stores]
    simp only [Includes, own _, loans _]
  exact (congrArg (fun s => Origins.mk s a.clean.held) stores).trans
    (congrArg (Origins.mk b.clean.storage) forwarded)

theorem services_congr {xs ys : List Service} (same : Equivalent xs ys) :
    services xs = services ys := by
  apply (service_order _).unique (service_order _)
  intro s
  rw [mem_services, mem_services]
  exact same s

namespace Groups

/-- Each accumulator has its own reduction rule. Argument cleaning
performs storage promotion before reducing held paths. -/
def clean (g : Groups) : Groups :=
  ⟨g.args.clean, (Compact.normalize .plain g.slots).kept,
    (Compact.normalize .plain g.captures).kept, Sources.services g.services⟩

/-- Every field is in the normal form prescribed for its kind. -/
structure Normal (g : Groups) : Prop where
  /-- Storage and held have distinct subsumption modes. -/
  args : g.args.Normal
  /-- Type slots are prefix canonical. -/
  slots : Canonical .plain g.slots
  /-- Environments are prefix canonical. -/
  captures : Canonical .plain g.captures
  /-- Services are strictly increasing. -/
  services : Increasing g.services

theorem normal (g : Groups) : Normal g.clean :=
  ⟨Origins.normal _, (Compact.normalize_ok _ _).canonical,
    (Compact.normalize_ok _ _).canonical, service_order _⟩

theorem size_clean (g : Groups) : g.clean.size ≤ g.size := by
  have a := Compact.normalize_length .plain g.args.storage
  have b := Compact.normalize_length .through
    (g.args.held ++ (Compact.normalize .plain g.args.storage).moved)
  rw [List.length_append] at b
  have c := Compact.normalize_length .plain g.slots
  have d := Compact.normalize_length .plain g.captures
  have e := services_le g.services
  simp only [size, clean, Origins.clean]
  omega

/-- Incremental merging agrees with a single batch over the original
entries, even when a later batch promotes a previously kept path. -/
theorem incremental (a b : Groups) : (a.clean.add b).clean = (a.add b).clean := by
  have service : Sources.services (a.clean.services ++ b.services) =
      Sources.services (a.services ++ b.services) := by
    apply services_congr
    intro s
    simp [clean]
  change Sources.services (Sources.services a.services ++ _) = _ at service
  simp only [clean, add, Origins.incremental, normalize_append, service]

@[simp] theorem clean_twice (g : Groups) : g.clean.clean = g.clean := by
  simpa using incremental g empty

end Groups

/-- The copied bound, when present, is always the last entry. -/
def finish (g : Groups) (copied : Bool) : List Origin :=
  if copied then g.emit ++ [.copiedReadOnly] else g.emit

theorem collect_finish (g : Groups) (copied : Bool) :
    Groups.collect (finish g copied) = g := by
  cases copied <;> simp [finish, Groups.collect_append, Groups.collect, Groups.one]

theorem finish_length (g : Groups) (copied : Bool) :
    (finish g copied).length = g.size + (if copied then 1 else 0) := by
  cases copied <;> simp [finish]

/-- Canonical order of a complete source list. -/
def normalize (xs : List Origin) :=
  finish (Groups.collect xs).clean (decide (.copiedReadOnly ∈ xs))

@[simp] theorem collect_normalize (xs : List Origin) :
    Groups.collect (normalize xs) = (Groups.collect xs).clean := collect_finish ..

@[simp] theorem marker_normalize (xs : List Origin) :
    .copiedReadOnly ∈ normalize xs ↔ .copiedReadOnly ∈ xs := by
  by_cases h : Origin.copiedReadOnly ∈ xs <;> simp [normalize, finish, h]

@[simp] theorem normalize_twice (xs : List Origin) : normalize (normalize xs) = normalize xs := by
  change finish (Groups.collect (normalize xs)).clean (decide (.copiedReadOnly ∈ normalize xs)) = _
  simp only [collect_normalize, Groups.clean_twice, marker_normalize]
  rfl

theorem normalize_merge (xs ys : List Origin) :
    normalize (normalize xs ++ ys) = normalize (xs ++ ys) := by
  change finish (Groups.collect (normalize xs ++ ys)).clean
      (decide (.copiedReadOnly ∈ normalize xs ++ ys)) =
    finish (Groups.collect (xs ++ ys)).clean (decide (.copiedReadOnly ∈ xs ++ ys))
  simp only [Groups.collect_append, collect_normalize, Groups.incremental, List.mem_append, marker_normalize]

theorem normalize_length (xs : List Origin) : (normalize xs).length ≤ xs.length := by
  rw [normalize, finish_length]
  simp only [decide_eq_true_eq]
  exact Nat.le_trans (Nat.add_le_add (Groups.collect xs).size_clean (Nat.le_refl _))
    (Groups.size_with_marker xs)

/-- The two-partition projection is recovered on all monomorphic rows. -/
theorem embed_normalize (xs : List Source) :
    normalize (xs.map embed) = (Origins.collect xs).clean.emit.map embed := by
  have free : Origin.copiedReadOnly ∉ xs.map embed := by
    intro h
    obtain ⟨s, _, hs⟩ := List.mem_map.mp h
    cases s <;> contradiction
  rw [normalize, Groups.collect_embed, finish, ite_eq_right (by simp [free])]
  simp [Groups.clean, Groups.emit, Origins.emit, List.map_map, Function.comp_def, embed,
    Compact.normalize, Compact.scan, Compact.initial, sort, services, order, dedup]

end Blood.Compiler.Signature.Sources
