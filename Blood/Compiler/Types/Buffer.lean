import Blood.Compiler.Types.Physical

/-! A physical comparison buffer uses two vectors of type IDs. A stack
removes both tails. A queue retains its processed prefix behind a cursor. -/
namespace Blood.Compiler.Types.Walk

/-- The emitter's two vectors always share one cursor. -/
inductive Buffer : Order → Type where
  /-- Checker stack. -/
  | stack (c : Columns) : Buffer .stack
  /-- Emitter queue and the index of the next entry. -/
  | queue (c : Columns) (i : Nat) (valid : i ≤ c.rows.length) : Buffer .queue

namespace Buffer

variable {o : Order}

/-- Denotation as a sequence of future comparisons. -/
def pending : Buffer o → List Pair
  | .stack c => c.rows.reverse
  | .queue c i _ => c.rows.drop i

/-- Initialize after the inline chain, using a fresh pair of vectors. -/
def initial (o : Order) (xs : List Pair) : Buffer o :=
  let empty : Columns := ⟨[], [], rfl⟩
  match o with
  | .stack => .stack (empty.push xs.reverse)
  | .queue => .queue (empty.push xs) 0 (Nat.zero_le _)

theorem pending_initial (order : Order) (xs : List Pair) : (initial order xs).pending = xs := by
  cases order <;> simp [initial, pending, Columns.rows_push, show (⟨[], [], rfl⟩ : Columns).rows = [] by rfl]

/-- The checker pushes last child first. The emitter appends in increasing order. -/
def append (b : Buffer o) (xs : List Pair) : Buffer o :=
  match b with
  | .stack c => .stack (c.push xs.reverse)
  | .queue c i valid => .queue (c.push xs) i (by rw [Columns.rows_push, List.length_append]; omega)

theorem pending_append (b : Buffer o) (xs : List Pair) :
    (b.append xs).pending = o.add b.pending xs := by
  cases b with
  | stack c => exact c.stack xs
  | queue c i valid => exact c.queue xs i valid

/-- Take the next two IDs together, preserving alignment. -/
def take : Buffer o → Option (Pair × Buffer o)
  | .stack c =>
    if hl : c.left = [] then none
    else
      have hr : c.right ≠ [] := fun empty =>
        hl (List.length_eq_zero_iff.mp (by rw [c.aligned, empty]; rfl))
      some ((c.left.getLast hl, c.right.getLast hr),
        .stack ⟨c.left.dropLast, c.right.dropLast, by simp [c.aligned]⟩)
  | .queue c i _ =>
    if h : i < c.rows.length then
      have bound : i < min c.left.length c.right.length := by
        simpa [Columns.rows] using h
      some ((c.left[i]'(by omega), c.right[i]'(by omega)), .queue c (i + 1) h)
    else none

private theorem stack_pop (c : Columns) (l : c.left ≠ []) (r : c.right ≠ []) :
    c.rows.reverse = (c.left.getLast l, c.right.getLast r) ::
      (c.left.dropLast.zip c.right.dropLast).reverse := by
  have aligned : c.left.dropLast.length = c.right.dropLast.length := by simp [c.aligned]
  have all := List.zip_append (r₁ := [c.left.getLast l]) (r₂ := [c.right.getLast r]) aligned
  rw [List.dropLast_concat_getLast, List.dropLast_concat_getLast] at all
  rw [Columns.rows, all, List.reverse_append]
  rfl

theorem take_pending (b : Buffer o) :
    b.pending = match b.take with
      | none => []
      | some (p, rest) => p :: rest.pending := by
  cases b with
  | stack c =>
    by_cases full : c.left = []
    · simp [take, full, pending, Columns.rows]
    · have r : c.right ≠ [] := fun h =>
        full (List.length_eq_zero_iff.mp (by rw [c.aligned, h]; rfl))
      simpa only [take, full, ↓reduceDIte, pending, Columns.rows] using stack_pop c full r
  | queue c i valid =>
    by_cases h : i < c.rows.length
    · simp only [take, h, ↓reduceDIte, pending]
      rw [List.drop_eq_getElem_cons h]
      simp [Columns.rows]
    · simp [take, pending, h, List.drop_eq_nil_of_le (Nat.le_of_not_gt h)]

end Buffer
end Blood.Compiler.Types.Walk
