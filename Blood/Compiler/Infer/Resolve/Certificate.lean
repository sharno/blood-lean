import Blood.Compiler.Infer.Resolve.Head

namespace Blood.Compiler.Infer

/-- A finite certificate for arenas read from test traces. Every entry
is checked, including entries unreachable from a particular query. -/
def checks (nodes : List Ty) (a : Arena) : Bool :=
  let slots := a.table.rows.slots
  (List.range slots.length).all (fun i =>
    slots[(climb slots slots.length ⟨i⟩).index]?.any Slot.terminal &&
      a.tys[i]?.any (fun t => decide (nodes[t.index]? = some (.infer i)))) &&
  nodes.all (fun row => (variableOf row).all fun v => decide (v.index < slots.length)) &&
  slots.all fun
    | .bound t => nodes[t.index]?.any (fun row => (variableOf row).isNone)
    | .unbound .. | .link _ => true

variable {nodes : List Ty} {a : Arena} {slots : List Slot} {v : Var}

theorem rooted (n : Nat) (h : Root slots (climb slots n v)) :
    ∃ xs, Chain slots v xs (climb slots n v) := by
  induction n generalizing v with
  | zero => exact ⟨[], .here h⟩
  | succ n ih =>
    rw [climb] at h ⊢
    split at h
    · rename_i p edge
      obtain ⟨xs, tail⟩ := ih h
      exact ⟨_, .via edge tail⟩
    all_goals exact ⟨[], .here h⟩

theorem checks_iff : checks nodes a = true ↔ Ready nodes a := by
  simp only [checks, Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.any_eq_true,
    Option.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, variables⟩, bound⟩
    constructor
    · intro v hv
      obtain ⟨_, path⟩ := rooted (v := v) (slots := a.table.rows.slots) _ (h v.index hv).1
      exact ⟨_, _, path⟩
    · intro i v row
      exact variables _ (List.mem_of_getElem? row) ⟨v⟩ rfl
    · exact fun v hv => (h v.index hv).2
    · intro i t row
      simpa [Option.any_eq_true] using bound _ (List.mem_of_getElem? row)
  · intro valid
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i hi
      obtain ⟨xs, r, path⟩ := valid.forest ⟨i⟩ hi
      rw [path.selected]
      exact ⟨path.root, valid.canonical ⟨i⟩ hi⟩
    · intro row mem v eq
      obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
      rw [variableOf_iff.mp eq] at hit
      exact valid.variables hit
    · intro slot mem
      cases slot with
      | link | unbound => trivial
      | bound t =>
        obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp mem
        simpa [Option.any_eq_true] using valid.bound hit

end Blood.Compiler.Infer
