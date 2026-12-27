import Blood.Compiler.Types.Node

/-! Indexed child access and safe reconstruction of the compiler's type nodes. -/
namespace Blood.Compiler.Ty
open Types

/-- Signature children are numbered from the first parameter to the result. -/
def signatureAt (ps : List (Binder × Nat)) (r i : Nat) : Option Nat :=
  if i < ps.length then ps[i]?.map Prod.snd else if i = ps.length then some r else none

/-- `ty_child_at` handles single-child nodes too, unlike `ty_kid`. -/
def childAt (t : Ty) (i : Nat) : Option Nat :=
  match t with
  | .named _ _ xs | .tuple xs => xs[i]?
  | .slice x | .buf x | .array _ x | .view x | .mut x | .simd x _ =>
    if i = 0 then some x else none
  | .fn ps r | .closure ps r _ => signatureAt ps r i
  | .unit | .never | .bool | .int .. | .float _ | .text | .param _ | .variant .. | .infer _ =>
    none

theorem signature_get (ps : List (Binder × Nat)) (r i : Nat) :
    signatureAt ps r i = (ps.map Prod.snd ++ [r])[i]? := by
  rw [List.getElem?_append, List.length_map, List.getElem?_map, List.getElem?_singleton]
  unfold signatureAt
  split
  · rfl
  · simp only [show i - ps.length = 0 ↔ i = ps.length by omega]

/-- Every present child and every out-of-range result agrees with the traversal. -/
theorem childAt_eq (t : Ty) (i : Nat) : t.childAt i = t.children[i]? := by
  cases t <;> simp only [childAt, children, layer, Layer.children, List.getElem?_singleton,
    List.getElem?_nil, signature_get]

/-- The comparison walk uses the `u32.MAX` sentinel off a table or beyond the last child. -/
def absent : Nat := 2^32 - 1

/-- Indexed comparison child of a present row. -/
def indexedAt (t : Ty) (i : Nat) : Option Nat :=
  match t with
  | .tuple xs | .named _ _ xs => xs[i]?
  | .fn ps r | .closure ps r _ => signatureAt ps r i
  | .unit | .never | .bool | .int .. | .float _ | .text | .param _ | .array .. |
    .slice _ | .buf _ | .view _ | .mut _ | .simd .. | .variant .. | .infer _ => none

/-- Read a comparison child in place, checking the parent ID first. -/
def kid (table : List Ty) (row i : Nat) : Nat :=
  (table[row]?.bind (·.indexedAt i)).getD absent

theorem indexedAt_eq (t : Ty) (i : Nat) : t.indexedAt i = t.layer.indexed[i]? := by
  cases t <;> simp only [indexedAt, layer, Layer.indexed, List.getElem?_nil, signature_get]

theorem kid_eq {table : List Ty} {row : Nat} {t : Ty} (present : table[row]? = some t)
    (i : Nat) : kid table row i = t.layer.indexed[i]?.getD absent := by
  simp [kid, present, indexedAt_eq]

/-- Read all comparison children of a known row in the actual index order. -/
theorem read_kids {table : List Ty} {row : Nat} {t : Ty} (present : table[row]? = some t) :
    (List.range t.layer.indexed.length).map (kid table row) = t.layer.indexed := by
  apply List.ext_getElem
  · simp
  · intro i _ valid
    simp only [List.getElem_map, List.getElem_range, kid_eq present,
      List.getElem?_eq_getElem valid, Option.getD_some]

/-- Rebuild a raw node from its payload and child vector. The caller checks arity
before using any child. No missing child can be mistaken for an existing ID. -/
def rebuild (h : Label Path) (xs : List Nat) : Option Ty :=
  match h with
  | .atom .unit => some .unit
  | .atom .never => some .never
  | .atom .bool => some .bool
  | .atom (.int s b) => some (.int s b)
  | .atom (.float b) => some (.float b)
  | .atom .text => some .text
  | .atom (.param p) => some (.param p)
  | .nominal .named p => some (.named p.slots p.forwarded xs)
  | .nominal (.variant i) p => some (.variant p.slots p.forwarded i)
  | .single .slice => xs.head?.map .slice
  | .single (.array n) => xs.head?.map (.array n)
  | .single (.simd n) => xs.head?.map (.simd · n)
  | .single .buf => xs.head?.map .buf
  | .single .mut => xs.head?.map .mut
  | .view => xs.head?.map .view
  | .group .tuple => some (.tuple xs)
  | .group (.fn modes) => xs.getLast?.map (.fn (modes.zip xs.dropLast))
  | .group (.closure modes f) => xs.getLast?.map (.closure (modes.zip xs.dropLast) · f)
  | .infer i => some (.infer i)

/-- The precise precondition of `ty_with_children` made executable. -/
def withChildren (t : Ty) (xs : List Nat) : Option Ty :=
  if xs.length = t.children.length then rebuild (t.layer.label id) xs else none

private theorem binders (ps : List (Binder × Nat)) :
    (ps.map Prod.fst).zip (ps.map Prod.snd) = ps := by
  rw [List.zip_map']
  exact List.map_id ps

/-- No type data is lost by splitting off the references to other rows. -/
theorem reconstruct (t : Ty) : rebuild (t.layer.label id) t.children = some t := by
  cases t <;> simp [children, layer, Layer.children, Layer.label, rebuild, binders]

/-- A raw head and an ordered child vector determine the original node. -/
theorem ext {a b : Ty} (h : a.layer.label id = b.layer.label id) (c : a.children = b.children) :
    a = b := by
  have eq := a.reconstruct
  rw [h, c, b.reconstruct] at eq
  exact Option.some.inj eq.symm

/-- Replacing children by their remapped IDs implements graph relocation. -/
theorem withChildren_remap (t : Ty) (f : Nat → Nat) :
    t.withChildren (t.children.map f) = some (t.remap f) := by
  rw [withChildren, ite_eq_left (List.length_map (f := f)), ← remap_children,
    ← remap_label t f id, reconstruct]

theorem split_signature {xs : List Nat} {n : Nat} (h : xs.length = n + 1) :
    ∃ ys r, xs = ys ++ [r] ∧ ys.length = n := by
  cases last : xs.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp last] at h; simp at h
  | some r =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨ys, r, rfl, by simpa using h⟩

private theorem relabel (t : Ty) {xs : List Nat} (len : xs.length = t.children.length) :
    ∃ u : Ty, u.layer.label id = t.layer.label id ∧ u.children = xs := by
  cases t <;> simp only [children, layer, Layer.children, List.length_nil, List.length_append,
    List.length_map, List.length_cons, Nat.zero_add] at len
  all_goals try
    have empty := List.length_eq_zero_iff.mp len
    subst xs
    exact ⟨_, rfl, rfl⟩
  all_goals try obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp len
  case named slots f args => exact ⟨.named slots f xs, rfl, rfl⟩
  case tuple => exact ⟨.tuple xs, rfl, rfl⟩
  case slice => exact ⟨.slice x, rfl, rfl⟩
  case array n _ => exact ⟨.array n x, rfl, rfl⟩
  case simd _ n => exact ⟨.simd x n, rfl, rfl⟩
  case buf => exact ⟨.buf x, rfl, rfl⟩
  case view => exact ⟨.view x, rfl, rfl⟩
  case «mut» => exact ⟨.mut x, rfl, rfl⟩
  case fn ps _ =>
    obtain ⟨ys, r, rfl, eq⟩ := split_signature len
    refine ⟨.fn ((ps.map Prod.fst).zip ys) r, ?_⟩
    simp [children, layer, Layer.label, Layer.children, List.map_fst_zip (by simp [eq] :
      (ps.map Prod.fst).length ≤ ys.length), List.map_snd_zip (by simp [eq] :
      ys.length ≤ (ps.map Prod.fst).length)]
  case closure ps _ f =>
    obtain ⟨ys, r, rfl, eq⟩ := split_signature len
    refine ⟨.closure ((ps.map Prod.fst).zip ys) r f, ?_⟩
    simp [children, layer, Layer.label, Layer.children, List.map_fst_zip (by simp [eq] :
      (ps.map Prod.fst).length ≤ ys.length), List.map_snd_zip (by simp [eq] :
      ys.length ≤ (ps.map Prod.fst).length)]

/-- Characterize every successful replacement, even if two copies of the same
ID are replaced with different children. -/
theorem withChildren_iff (t u : Ty) (xs : List Nat) :
    t.withChildren xs = some u ↔
      xs.length = t.children.length ∧ u.layer.label id = t.layer.label id ∧ u.children = xs := by
  unfold withChildren
  split
  next len =>
    obtain ⟨v, label, kids⟩ := relabel t len
    constructor
    · intro eq
      rw [← label, ← kids, reconstruct] at eq
      cases eq
      exact ⟨len, label, kids⟩
    · rintro ⟨_, head, rfl⟩
      rw [← head, reconstruct]
  next bad => simp [bad]

/-- A traversal that preserves arity can always reconstruct the constructor. -/
theorem withChildren_total (t : Ty) {xs : List Nat} (len : xs.length = t.children.length) :
    ∃ u, t.withChildren xs = some u := by
  obtain ⟨u, label, kids⟩ := relabel t len
  exact ⟨u, (withChildren_iff t u xs).mpr ⟨len, label, kids⟩⟩

end Blood.Compiler.Ty
