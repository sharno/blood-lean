import Blood.Compiler.Overlap.Specification

namespace Blood.Compiler.Overlap

/-- CFG index temporaries are ordinals with 32-bit representations. -/
structure Temp where
  /-- Private payload exposed by Ordinal.index. -/
  raw : UInt32
deriving DecidableEq

/-- CFG paths share their field indices with the graph bridge. -/
abbrev CfgStep := Step Temp

/-- The three bounds annotations carried by a BIR index. These do not
contribute to projection identity. -/
inductive Bounds where
  /-- A runtime guard is required. -/
  | checked
  /-- The index check has already been proved. -/
  | proved
  /-- A known inclusive maximum. -/
  | indexMax (max : UInt64)
deriving DecidableEq

/-- All five forms in compiler/bir/types.blood, including the metadata
that the shared classifier must ignore. -/
inductive Bir where
  /-- Enum payload. -/
  | variant (variant : UInt32) (field : UInt64) (ty : UInt32)
  /-- Record field. -/
  | field (field : UInt64) (ty : UInt32)
  /-- Indexed element. -/
  | index (reg ty : UInt32) (bounds : Bounds)
  /-- Indirection through a value. -/
  | deref (ty : UInt32) (mutable : Bool)
  /-- Union member. -/
  | unionField (field : UInt64) (ty : UInt32)
deriving DecidableEq

/-- The field indices stored in BIR are 64-bit. A lowering witness
will ensure they have not been aliased by narrowing. -/
def Bir.project : Bir → Key
  | .field f _ => .field f.toUInt32.toNat
  | .variant v f _ => .payload v.toNat f.toUInt32.toNat
  | .index .. => .element
  | .deref .. => .deref
  | .unionField f _ => .unionField f.toUInt32.toNat

/-- Extract an index register before the shared projection erases it. -/
def Bir.register : Bir → Option UInt32
  | .index r _ _ => some r
  | .field .. | .variant .. | .deref .. | .unionField .. => none

/-- Shape of blood.place.HoleStep. Every step generated below has an
index exactly when its projection is an element. -/
structure Hole where
  /-- The projection used by alias analysis. -/
  key : Key
  /-- Identity for restoration, even if two runtime indices agree. -/
  index : Option UInt32
deriving DecidableEq

/-- Encode a CFG step while retaining its temporary. -/
def cfgHole (s : CfgStep) : Hole :=
  ⟨s.eraseIndex, match s with
    | .index t => some t.raw
    | .field _ | .payload .. | .deref | .unionField _ => none⟩

/-- Encode a BIR projection while retaining the corresponding register. -/
def birHole (s : Bir) : Hole := ⟨s.project, s.register⟩

/-- Restore a step only from a well-formed pair of fields. -/
def Hole.decode : Hole → Option CfgStep
  | ⟨.index _, some i⟩ => some (.index ⟨i⟩)
  | ⟨.field f, none⟩ => some (.field f)
  | ⟨.payload v f, none⟩ => some (.payload v f)
  | ⟨.deref, none⟩ => some .deref
  | ⟨.unionField f, none⟩ => some (.unionField f)
  | ⟨.index _, none⟩ | ⟨.field _, some _⟩ | ⟨.payload .., some _⟩
  | ⟨.deref, some _⟩ | ⟨.unionField _, some _⟩ => none

theorem decode_cfg (s : CfgStep) : (cfgHole s).decode = some s := by cases s <;> rfl

theorem cfgHole_injective {a b : CfgStep} : cfgHole a = cfgHole b ↔ a = b := by
  constructor
  · intro eq
    apply Option.some.inj
    rw [← decode_cfg a, eq, decode_cfg]
  · exact congrArg cfgHole

theorem decode_bir (s : Bir) : ∃ t, (birHole s).decode = some t ∧ cfgHole t = birHole s := by
  cases s <;> exact ⟨_, rfl, rfl⟩

/-- The actual lowering chooses BIR type tags and bounds annotations.
Only the logical position, the field width and the index renaming matter
to this correspondence. -/
inductive Lowers (rename : Temp → UInt32) : CfgStep → Bir → Prop where
  /-- Record field. -/
  | field (i : UInt32) (ty) : Lowers rename (.field i.toNat) (.field i.toUInt64 ty)
  /-- Tagged variant. -/
  | variant (v i : UInt32) (ty) :
      Lowers rename (.payload v.toNat i.toNat) (.variant v i.toUInt64 ty)
  /-- The index register may be renamed at lowering. -/
  | index (temp ty bounds) : Lowers rename (.index temp) (.index (rename temp) ty bounds)
  /-- Dereference. -/
  | deref (ty mutable) : Lowers rename .deref (.deref ty mutable)
  /-- Overlapping union member. -/
  | unionField (i : UInt32) (ty) :
      Lowers rename (.unionField i.toNat) (.unionField i.toUInt64 ty)

variable {rename : Temp → UInt32} {a b : CfgStep} {p q : Bir}

theorem Lowers.project (lower : Lowers rename a p) : p.project = a.eraseIndex := by
  cases lower <;> simp [Bir.project, Step.eraseIndex]

/-- Reconstruct the temporary from the stored ordinal before renaming it. -/
def Hole.renameIndex (rename : Temp → UInt32) (h : Hole) : Hole :=
  { h with index := h.index.map fun i => rename ⟨i⟩ }

theorem Lowers.hole (lower : Lowers rename a p) : birHole p = (cfgHole a).renameIndex rename := by
  unfold birHole
  rw [lower.project]
  cases lower <;> rfl

theorem Lowers.hole_iff (left : Lowers rename a p) (right : Lowers rename b q)
    (faithful : ∀ x y, rename x = rename y → x = y) :
    birHole p = birHole q ↔ a = b := by
  rw [left.hole, right.hole]
  refine ⟨?_, fun h => h ▸ rfl⟩
  intro same
  apply cfgHole_injective.mp
  obtain ⟨key, reg⟩ := Hole.mk.inj same
  have ix : (cfgHole a).index = (cfgHole b).index := by
    cases l : (cfgHole a).index <;> cases r : (cfgHole b).index <;>
      simp [l, r] at reg ⊢
    exact congrArg Temp.raw (faithful _ _ reg)
  change Hole.mk (cfgHole a).key (cfgHole a).index = Hole.mk (cfgHole b).key (cfgHole b).index
  rw [key, ix]

/-- Pointwise lowering, preserving order and length. -/
inductive Lowered (rename : Temp → UInt32) : List CfgStep → List Bir → Prop where
  /-- The root has no projections. -/
  | nil : Lowered rename [] []
  /-- Extend two corresponding chains. -/
  | cons {x p xs ps} (head : Lowers rename x p) (tail : Lowered rename xs ps) :
      Lowered rename (x :: xs) (p :: ps)

/-- Both vocabularies erase all index information when checking alias
possibility. This direction never requires an injective register map. -/
theorem chain_keys {xs : List CfgStep} {ps : List Bir}
    (lower : Lowered rename xs ps) :
    ps.map Bir.project = xs.map Step.eraseIndex := by
  induction lower with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, h.project, ih]

/-- Exact equality of two lists of holes survives lowering with an
injective renaming. Reusing a register for different index temporaries
would require an additional lifetime argument. -/
theorem chain_holes {xs ys : List CfgStep} {ps qs : List Bir}
    (left : Lowered rename xs ps) (right : Lowered rename ys qs)
    (faithful : ∀ x y, rename x = rename y → x = y) :
    ps.map birHole = qs.map birHole ↔ xs = ys := by
  induction left generalizing ys qs with
  | nil => cases right <;> simp
  | cons head _ ih =>
    cases right with
    | nil => simp
    | cons other rest =>
      simp only [List.map_cons, List.cons.injEq, head.hole_iff other faithful, ih rest]

theorem chain_alias {xs ys : List CfgStep} {ps qs : List Bir}
    (left : Lowered rename xs ps) (right : Lowered rename ys qs) :
    aliases (ps.map Bir.project) (qs.map Bir.project) =
      aliases (xs.map Step.eraseIndex) (ys.map Step.eraseIndex) := by
  rw [chain_keys left, chain_keys right]

end Blood.Compiler.Overlap
