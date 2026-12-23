import Blood.Compiler.Types.Driver

/-! The 16-step inline chain before Blood switches to a stack or queue. -/
namespace Blood.Compiler.Types.Walk

variable {δ : Type} [DecidableEq δ] {a : Arena δ} {order : Order} {x y : Nat}

/-- Stay in registers while a node contributes just one child. A wider node
starts both vectors together. At the cutoff the current pair is still pending. -/
def chain (a : Arena δ) (order : Order) : Nat → Nat → Nat → Nat → Option Bool
  | 0, fuel, u, v => drive a order fuel 16 [] (Buffer.initial order [(u, v)])
  | _ + 1, 0, _, _ => none
  | left + 1, fuel + 1, u, v =>
    if u = v then some true
    else
      match expand a.name a.nodes u a.name a.nodes v with
      | none => some false
      | some [] => some true
      | some [(i, j)] => chain a order left fuel i j
      | some (p :: q :: tail) =>
        drive a order fuel (16 - left) [] (Buffer.initial order (p :: q :: tail))

private theorem start_vectors {left fuel : Nat} {ps : List Pair}
    (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32) (cut : left ≤ 16)
    (ids : Every (fun u v => Fits (u, v)) ps) :
    drive a order fuel (16 - left) [] (Buffer.initial order ps) =
      run a order fuel left [] ps := by
  have sim := drive_eq (b := Buffer.initial order ps) (seen := []) (fuel := fuel)
    (spent := 16 - left) valid small (by rwa [Buffer.pending_initial]) (by simp) (fun _ => rfl)
  rwa [List.map_nil, Buffer.pending_initial, show 16 - (16 - left) = left by omega] at sim

theorem chain_eq {left fuel : Nat} (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (cut : left ≤ 16) (ids : Fits (x, y)) :
    chain a order left fuel x y = run a order fuel left [] [(x, y)] := by
  induction left generalizing fuel x y with
  | zero =>
    rw [chain]
    exact start_vectors (left := 0) valid small cut (every_cons.mpr ⟨ids, by simp [Every]⟩)
  | succ left ih =>
    cases fuel with
    | zero => rw [chain, run.eq_2]
    | succ fuel =>
      rw [chain, run.eq_3]
      by_cases same : x = y
      · simp [same, run]
      simp only [same, List.not_mem_nil, or_self, ↓reduceIte]
      cases out : expand a.name a.nodes x a.name a.nodes y with
      | none => rfl
      | some kids =>
        have bounds := childrenFit valid small out
        have empty : order.add [] kids = kids := by cases order <;> simp [Order.add]
        simp only [empty, record, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        cases kids with
        | nil => rw [run.eq_1]
        | cons p rest =>
          obtain ⟨i, j⟩ := p
          cases rest with
          | nil => exact ih (Nat.le_of_succ_le cut) (every_cons.mp bounds).1
          | cons q tail => exact start_vectors valid small (Nat.le_of_succ_le cut) bounds

/-- The exact-comparison driver with both optimized paths. -/
def physical (a : Arena δ) (order : Order) (x y : Nat) : Option Bool :=
  chain a order 16 (budget a.nodes 16) x y

theorem physical_eq (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    physical a order x y = check a order x y := by
  exact chain_eq valid small (Nat.le_refl 16) ⟨Nat.lt_of_lt_of_le left small,
    Nat.lt_of_lt_of_le right small⟩

/-- The executable checker and emitter models both decide tree equality. -/
theorem physical_exact (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) (o : Order) :
    (physical a o x y = some true ↔ a.Same x a y) ∧
    (physical a o x y = some false ↔ ∃ path, a.observe x path ≠ a.observe y path) ∧
    physical a o x y ≠ none := by
  rw [physical_eq valid small left right]
  exact ⟨exact_iff valid left right, different_iff valid left right, total a o x y 16⟩

theorem checker_emitter (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (left : x < a.nodes.length) (right : y < a.nodes.length) :
    physical a .stack x y = physical a .queue x y := by
  rw [physical_eq valid small left right, physical_eq valid small left right]
  exact order_independent valid left right ..

end Blood.Compiler.Types.Walk
