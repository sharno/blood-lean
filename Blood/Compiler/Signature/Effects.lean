import Blood.Compiler.Signature.Compact.Scan

namespace Blood.Compiler.Signature
open Overlap (Key)
open Std

variable {a b : ParamPath} {m : Mode} {ps qs : List ParamPath}

theorem parent_mono {xs ys : List Key} (h : xs <+: ys) :
    commonParent xs <+: commonParent ys := by
  obtain ⟨tail, rfl⟩ := h
  induction xs with
  | nil => simp [commonParent]
  | cons x xs ih => cases x <;> simp [commonParent, ih]

/-- Argument substitution respects path coverage even when subscripts
are unknown and the memory model stops at the first wildcard. -/
theorem Covers.resolve (h : Covers a b) (args : Arguments) :
    a.resolve args <+: b.resolve args := by
  rw [ParamPath.resolve, ParamPath.resolve, h.same, List.prefix_append_right_inj]
  exact parent_mono h.prefixOf

/-- Interpreted signature effects after actual arguments are supplied. -/
def rebase (args : Arguments) (ps : List ParamPath) := ps.map (ParamPath.resolve args)

theorem Represents.effect (h : Represents m ps qs) (args : Arguments) :
    Blood.Covers (rebase args qs) (rebase args ps) := by
  intro target mem
  obtain ⟨original, old, rfl⟩ := List.mem_map.mp mem
  obtain ⟨new, retained, smaller⟩ := h.covers original old
  exact ⟨_, List.mem_map_of_mem retained, smaller.toCovers.resolve args⟩

/-- No caller view is newly blocked or newly admitted by normalization. -/
theorem Represents.exact_views (h : Represents m ps qs) (args : Arguments) (view : Path) :
    avoids view (rebase args qs) = avoids view (rebase args ps) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro ok
    rw [avoids, List.all_eq_true]
    exact fun x mem => decide_eq_true ((h.effect args).apart ok x mem)
  · intro ok
    simp only [avoids, List.all_eq_true, rebase, List.mem_map] at ok ⊢
    rintro x ⟨p, mem, rfl⟩
    exact ok _ ⟨p, h.origin _ mem, rfl⟩

/-- The mode used when the compiler records one member of an effects
table. A write may not subsume a change through a handle. -/
def mode : Effect → Mode
  | .read => .plain
  | .change => .through

/-- Normalize a complete flattened table, including the parameter
keys which keep different arguments separate. -/
def compact (b : Body) (k : Effect) :=
  (Compact.normalize (mode k) (b.table k).flatten).kept

theorem compact_ok (b : Body) (k : Effect) :
    Represents (mode k) (b.table k).flatten (compact b k) :=
  (Compact.normalize_ok _ _).represents

theorem same_views (b : Body) (k : Effect) (args : Arguments) (view : Path) :
    avoids view (rebase args (compact b k)) = avoids view (b.claims args k) :=
  (compact_ok b k).exact_views _ _

variable {body : Body} {args : Arguments} {target : Path} {touch : Touch}

/-- Every externally visible direct effect in a validated body still
has a representative after both sorts of compaction. -/
theorem covers_touch {values : Indices} (valid : body.checkEffects = true)
    (seen : touch ∈ body.touches)
    (found : touch.resolve args body.binders values = some target) :
    ∃ path ∈ rebase args (compact body touch.mode), path <+: target := by
  obtain ⟨q, member, covers⟩ := effect_covered valid seen found
  obtain ⟨p, listed, smaller⟩ := (compact_ok body touch.mode).effect args q member
  exact ⟨p, listed, smaller.trans covers⟩

/-- The caller may check only the compacted write set. This covers
every finite trace of direct writes in the original graph. -/
theorem unchanged {trace : List Path} {before after : Value} {view : Path}
    (valid : body.checkEffects = true)
    (safe : avoids view (rebase args (compact body .change)) = true)
    (changes : Changes body args trace) (writes : ApplyWrites before trace after) :
    after.read view = before.read view :=
  exported_view_preserved valid ((same_views _ _ _ _).symm.trans safe) changes writes

end Blood.Compiler.Signature
