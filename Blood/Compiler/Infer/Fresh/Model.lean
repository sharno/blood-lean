import Blood.Compiler.Infer.Fresh.Initial

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}

/-- The new variable is indexed by the old length of the slot column. -/
def variableId (a : Arena) : Var := ⟨a.table.rows.slots.length⟩

/-- First free physical index in the type table. -/
def typeId (nodes : List Ty) : TypeId := ⟨nodes.length⟩

/-- Row supplied to the interner, before the variable is published. -/
def node (a : Arena) : Ty := .infer (variableId a).index

/-- The four pushes in InferTable.fresh preserve existing entries,
marks, undo data and all scratch state. -/
def publish (a : Arena) (o : Origin) (k : Constraint) (t : TypeId) : Arena :=
  { table := { a.table with rows := ⟨a.table.rows.slots ++ [.unbound o k],
                 a.table.rows.ranks ++ [0]⟩ }
    tys := a.tys ++ [t]
    origins := a.origins ++ [o] }

/-- Successful state after interning and all four pushes. -/
def allocate (nodes : List Ty) (s : State) (o : Origin) (k : Constraint) : State :=
  ⟨publish s.arena o k (typeId nodes), s.scratch⟩

/-- A ready table contains no reference to a future variable, so an
interning hit for the new variable would contradict its input contract. -/
theorem absent (ready : Ready nodes a) : node a ∉ nodes := by
  intro mem
  obtain ⟨_, hit⟩ := List.mem_iff_getElem?.mp mem
  exact Nat.lt_irrefl _ (ready.variables hit)

/-- Distinct variables require distinct canonical rows, even if
noncanonical duplicates also exist. -/
theorem count_variables (ready : Ready nodes a) :
    a.table.rows.slots.length ≤ (nodes.filterMap variableOf).length := by
  have sub : List.range a.table.rows.slots.length ⊆ (nodes.filterMap variableOf).map Var.index := by
    intro i mem
    obtain ⟨t, _, hit⟩ := ready.canonical ⟨i⟩ (List.mem_range.mp mem)
    exact List.mem_map.mpr ⟨⟨i⟩, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hit, rfl⟩, rfl⟩
  have bound := List.nodup_range.length_le_of_subset sub
  rw [List.length_range, List.length_map] at bound
  exact bound

theorem count (ready : Ready nodes a) : a.table.rows.slots.length ≤ nodes.length :=
  Nat.le_trans (count_variables ready) (List.length_filterMap_le ..)

/-- A concrete row, for example the initial Unit, leaves a representable
variable ordinal even when the last legal type ID is already in use. -/
theorem count_strict {row : Ty} (ready : Ready nodes a) (member : row ∈ nodes)
    (concrete : variableOf row = none) : a.table.rows.slots.length < nodes.length := by
  obtain ⟨prefixRows, suffix, rfl⟩ := List.mem_iff_append.mp member
  apply Nat.lt_of_le_of_lt (count_variables ready)
  have left := List.length_filterMap_le (f := variableOf) (l := prefixRows)
  have right := List.length_filterMap_le (f := variableOf) (l := suffix)
  simp only [List.filterMap_append, List.filterMap_cons, concrete, List.length_append, List.length_cons]
  omega

/-- The source constructs the variable ordinal before calling the
interner. Room for another type guarantees both ordinals fit in u32. -/
theorem ordinals (ready : Ready nodes a) (space : nodes.length < 2^32) :
    (variableId a).index < 2^32 ∧ (typeId nodes).index < 2^32 :=
  ⟨Nat.lt_of_le_of_lt (count ready) space, space⟩

theorem aligned (old : Aligned a) : Aligned (publish a o k t) := by
  constructor <;> simp [publish, old.names, old.origins]

theorem root : Root (publish a o k t).table.rows.slots (variableId a) :=
  ⟨.unbound o k, List.getElem?_concat_length, rfl⟩

theorem unbound : Free (publish a o k t) (variableId a) (variableId a) k :=
  ⟨[], o, .here root, List.getElem?_concat_length⟩

end Blood.Compiler.Infer.Fresh
