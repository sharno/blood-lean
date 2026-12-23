import Blood.Compiler.Types.Sound

/-! Bound the number of work-list operations without assuming a tree-shaped
input. An expansion either uses one inline step or a previously unseen key. -/
namespace Blood.Compiler.Types.Walk

private def square (n : Nat) : List Pair :=
  (List.range n).flatMap fun x => (List.range n).map fun y => (x, y)

private theorem square_length (n : Nat) : (square n).length = n * n := by
  simp only [square, List.length_flatMap, List.length_map, List.length_range, List.map_const',
    List.sum_replicate_nat]

private theorem mark_mem {x y n : Nat} (hx : x < n) (hy : y < n) :
    key x y ∈ square n := by
  exact List.mem_flatMap.mpr ⟨min x y, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨max x y, List.mem_range.mpr (by omega), rfl⟩⟩

/-- Every key corresponds to a real ordered pair. Entries are never evicted. -/
private def Keys (n : Nat) (seen : List Pair) : Prop :=
  seen.Nodup ∧ seen ⊆ square n

variable {n warm x y : Nat} {seen ps kids : List Pair}

private theorem insert (old : Keys n seen) (fresh : key x y ∉ seen)
    (hx : x < n) (hy : y < n) :
    Keys n (record warm seen x y) ∧
    warm - 1 + (n * n - (record warm seen x y).length) + 1 = warm + (n * n - seen.length) := by
  by_cases empty : warm = 0
  · have valid : Keys n (key x y :: seen) :=
      ⟨List.nodup_cons.mpr ⟨fresh, old.1⟩, List.cons_subset.mpr ⟨mark_mem hx hy, old.2⟩⟩
    have count := valid.1.length_le_of_subset valid.2
    rw [square_length, List.length_cons] at count
    rw [record, ite_eq_left empty]
    exact ⟨valid, by rw [List.length_cons]; omega⟩
  · rw [record, ite_eq_right empty]
    exact ⟨old, by omega⟩

private theorem child_bound {table : List Ty} {p : Ty} (mem : p ∈ table) :
    p.children.length ≤ (table.flatMap Ty.children).length := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem mem
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

/-- Each available expansion can put at most one table's worth of edges
on the work list. The current work is charged separately. -/
private def cost (table : List Ty) (warm : Nat) (seen ps : List Pair) : Nat :=
  ps.length + (warm + (table.length * table.length - seen.length)) *
    (table.flatMap Ty.children).length

variable {δ : Type} [DecidableEq δ] {a : Arena δ} {order : Order}

private theorem decrease (keys : Keys a.nodes.length seen) (fresh : key x y ∉ seen)
    (out : expand a.name a.nodes x a.name a.nodes y = some kids) :
    Keys a.nodes.length (record warm seen x y) ∧
    cost a.nodes (warm - 1) (record warm seen x y) (order.add ps kids) <
      cost a.nodes warm seen ((x, y) :: ps) := by
  obtain ⟨p, q, pa, qb, _, _, rfl⟩ := expansion out
  obtain ⟨ok, delta⟩ := insert (warm := warm) keys fresh
    (List.getElem?_eq_some_iff.mp pa).choose (List.getElem?_eq_some_iff.mp qb).choose
  refine ⟨ok, ?_⟩
  have bound := child_bound (List.mem_of_getElem? pa)
  unfold cost
  rw [order.length_add, List.length_zip, List.length_cons, ← delta, Nat.succ_mul]
  omega

private theorem terminates {fuel : Nat} (keys : Keys a.nodes.length seen)
    (room : cost a.nodes warm seen ps ≤ fuel) : run a order fuel warm seen ps ≠ none := by
  induction fuel generalizing warm seen ps with
  | zero =>
    cases ps with
    | nil => simp [run]
    | cons =>
      unfold cost at room
      rw [List.length_cons] at room
      omega
  | succ fuel ih =>
    cases ps with
    | nil => simp [run]
    | cons pair rest =>
      obtain ⟨u, v⟩ := pair
      rw [run.eq_3]
      split
      · apply ih keys
        unfold cost at *
        rw [List.length_cons] at room
        omega
      next fresh =>
        split
        · simp
        next children out =>
          obtain ⟨valid, less⟩ := decrease (order := order) (ps := rest) (warm := warm)
            keys (fun hit => fresh (.inr hit)) out
          exact ih valid (by omega)

/-- Every finite table admits a definite answer, including malformed inputs
and graphs with cycles. Agreement with the checker on valid inputs is separate. -/
theorem total (a : Arena δ) (order : Order) (x y warm : Nat) :
    check a order x y warm ≠ none := by
  apply terminates
  · simp [Keys]
  · simp [cost, budget]

end Blood.Compiler.Types.Walk
