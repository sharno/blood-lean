import Blood.Compiler.Region.State

/-! The concrete runtime retains dead pointers. Erasing them commutes
with both lifetime boundaries, including re-entry at an old site. -/
namespace Blood.Compiler.Region

private theorem lookup_map {κ α β : Type} [DecidableEq κ] (f : α → β)
    (xs : List (κ × α)) (k : κ) :
    (xs.map fun p => (p.1, f p.2)).lookup k = (xs.lookup k).map f := by
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨j, v⟩ := p
    simp only [List.map_cons, List.lookup_cons]
    split <;> simp [ih]

variable (s : State Ticket)

theorem stack_lookup (i : Nat) :
    s.erase.stack.lookup i = (s.stack.lookup i).map (fun _ => ()) := by
  exact lookup_map (fun _ => ()) s.stack i

theorem erase_read (r : Root) :
    s.erase.read r = (s.read r).map Cell.hide := by
  simp only [State.read, State.erase, lookup_map]
  cases s.slots.lookup r with
  | none => rfl
  | some v =>
    cases v with
    | vacant | bits => rfl
    | slice i t =>
      by_cases h : s.stack.lookup i = some t
      · simp [Cell.erase, Cell.live, h, Cell.hide, lookup_map (fun _ : Ticket => ()), Option.filter]
      · simp [Cell.erase, Cell.live, h, Option.filter]

theorem erased_live {r : Root} {v : Cell Ticket} (read : s.read r = some v) :
    v.erase s.stack = v.hide := by
  obtain ⟨_, valid⟩ := Option.filter_eq_some_iff.mp read
  simp [Cell.erase, valid]

theorem erase_put (r : Root) (v : Cell Ticket) :
    (s.put r v).erase = s.erase.put r (v.erase s.stack) := by
  simp only [State.erase, State.put, List.map_cons, List.filter_map]
  rfl

theorem erase_clear (ids : List Nat) :
    (s.clear ids).erase = s.erase.clear ids := by
  simp only [State.erase, State.clear, List.filter_map]
  rfl

private theorem push_erase {i : Nat} (notLive : s.stack.lookup i = none)
    {p : Root × Cell Ticket} (mem : p ∈ s.slots) :
    p.2.erase ((i, s.fresh) :: s.stack) = p.2.erase s.stack := by
  obtain ⟨r, v⟩ := p
  cases v with
  | vacant | bits => rfl
  | slice j t =>
    by_cases eq : j = i
    · subst j
      have diff := s.fresh_slot mem
      simp [Cell.erase, Cell.live, notLive, diff]
    · have ne : (j == i) = false := by simp [eq]
      simp [Cell.erase, Cell.live, List.lookup_cons, ne]

theorem erase_enter (i : Nat) :
    s.erase.enter checker i = (s.enter runtime i).map State.erase := by
  simp only [State.enter, stack_lookup, Option.isSome_map]
  cases h : s.stack.lookup i with
  | some => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      State.erase, List.map_cons, checker, runtime, Option.some.injEq, State.mk.injEq, true_and]
    apply List.map_congr_left
    intro p mem
    rw [push_erase s h mem]

private theorem retire_erase {i : Nat} {t : Ticket} {stack : List (Nat × Ticket)}
    (popped : stack.lookup i = none) (v : Cell Ticket) :
    (v.erase ((i,t) :: stack)).retire i = v.erase stack := by
  cases v with
  | vacant | bits => rfl
  | slice j tag =>
    by_cases eq : j = i
    · subst j
      by_cases same : t = tag <;> simp [Cell.erase, Cell.live, Cell.hide, Cell.retire, popped, same]
    · have ne : (j == i) = false := by simp [eq]
      by_cases seen : stack.lookup j = some tag <;>
        simp [Cell.erase, Cell.live, Cell.hide, Cell.retire, List.lookup_cons, ne, eq, seen]

theorem erase_leave (i : Nat) :
    s.erase.leave checker i = (s.leave runtime i).map State.erase := by
  obtain ⟨stack, slots⟩ := s
  cases stack with
  | nil => rfl
  | cons head rest =>
    obtain ⟨j, tag⟩ := head
    simp only [State.leave, State.erase, List.map_cons, lookup_map (fun _ : Ticket => ()),
      Option.isNone_map]
    split
    · rename_i ok
      obtain ⟨rfl, tail⟩ := ok
      have popped := Option.isNone_iff_eq_none.mp tail
      simp only [checker, runtime, State.erase, Option.pure_def, Option.map_some, Option.some.injEq,
        State.mk.injEq, true_and, List.map_map, Function.comp_def, id_eq]
      apply List.map_congr_left
      intro p _
      rw [retire_erase popped]
    · rfl

end Blood.Compiler.Region
