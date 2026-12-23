import Blood.Compiler.Types.Complete

namespace Blood.Compiler.Types.Arena

variable {δ : Type} {a b c : Arena δ} {x y : Nat} {f : Nat → Nat}

/-- A relocated subgraph may be smaller than the ambient arena. Edges
stay in the chosen part. Different old IDs may have the same new ID. -/
structure Copy (a b : Arena δ) (part : Nat → Prop) (f : Nat → Nat) : Prop where
  /-- Each requested row exists on both sides with precisely the new edges. -/
  row : ∀ i, part i → ∃ p : Ty, a.nodes[i]? = some p ∧ b.nodes[f i]? = some (p.remap f)
  /-- No dangling references in the part being copied. -/
  closed : ∀ i p, part i → a.nodes[i]? = some p → ∀ j ∈ p.children, part j
  /-- The same raw nominal slot can have different meanings in two
  modules. We require agreement only on the nodes being relocated. -/
  names : ∀ i p, part i → a.nodes[i]? = some p →
    p.layer.label a.name = p.layer.label b.name

variable {part : Nat → Prop}

theorem Copy.preserves (ok : Copy a b part f) (root : part x) : a.Same x b (f x) := by
  apply coinduct (R := fun i j => part i ∧ j = f i) _ ⟨root, rfl⟩
  rintro i _ ⟨here, rfl⟩
  obtain ⟨p, src, dst⟩ := ok.row _ here
  refine ⟨p, p.remap f, src, dst, ?_, ?_, ?_⟩
  · rw [Ty.remap_label, ok.names i p here src]
  · simp [Ty.remap_children]
  · intro u v mem
    obtain ⟨k, left, right⟩ := rows_zip.mp mem
    rw [Ty.remap_children, List.getElem?_map, left, Option.map_some, Option.some.injEq] at right
    exact ⟨ok.closed i p here src u (List.mem_of_getElem? left), right.symm⟩

/-- Sharing, allocating a fresh copy, or deduplicating a row cannot
change comparison with a third type. -/
theorem Copy.compare (ok : Copy a b part f) (root : part x) :
    b.Same (f x) c y ↔ a.Same x c y :=
  ⟨fun h => (ok.preserves root).trans h, fun h => (ok.preserves root).symm.trans h⟩

/-- Extending an arena with arbitrary rows preserves the closed original. -/
theorem append_copy (valid : Closed a.nodes) (suffix : List Ty) :
    Copy a ⟨a.nodes ++ suffix, a.name⟩ (fun i => i < a.nodes.length) id := by
  constructor
  · intro i h
    refine ⟨a.nodes[i], List.getElem?_eq_getElem h, ?_⟩
    have eq : (a.nodes[i]).remap id = a.nodes[i] :=
      Ty.ext (Ty.remap_label ..) (by simp [Ty.remap_children])
    exact (List.getElem?_append_left h).trans ((List.getElem?_eq_getElem h).trans
      (congrArg some eq.symm))
  · exact fun _ _ _ src => (valid _ (List.mem_of_getElem? src)).2
  · exact fun _ _ _ _ => rfl

/-- The destination may have extra types, including copies from other
roots. All comparisons between the copied roots are preserved. -/
theorem Copy.check [DecidableEq δ] (ok : Copy a b part f)
    (source : Closed a.nodes) (target : Closed b.nodes) (l : part x) (r : part y)
    (o p : Walk.Order) (w z : Nat) :
    Walk.check a o x y w = Walk.check b p (f x) (f y) z := by
  obtain ⟨_, x₁, x₂⟩ := ok.row _ l
  obtain ⟨_, y₁, y₂⟩ := ok.row _ r
  have left := (List.getElem?_eq_some_iff.mp x₁).choose
  have right := (List.getElem?_eq_some_iff.mp y₁).choose
  have first := (List.getElem?_eq_some_iff.mp x₂).choose
  have second := (List.getElem?_eq_some_iff.mp y₂).choose
  have matchTrue : Walk.check a o x y w = some true ↔ Walk.check b p (f x) (f y) z = some true := by
    rw [Walk.exact_iff source left right, Walk.exact_iff target first second]
    exact ⟨fun h => (ok.preserves l).symm.trans (h.trans (ok.preserves r)),
      fun h => (ok.preserves l).trans (h.trans (ok.preserves r).symm)⟩
  have aa := Walk.total a o x y w
  have bb := Walk.total b p (f x) (f y) z
  obtain ⟨v, xeq⟩ := Option.ne_none_iff_exists'.mp aa
  obtain ⟨u, yeq⟩ := Option.ne_none_iff_exists'.mp bb
  rw [xeq, yeq] at matchTrue ⊢
  cases v <;> cases u <;> simp_all

end Blood.Compiler.Types.Arena
