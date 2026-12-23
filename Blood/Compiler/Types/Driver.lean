import Blood.Compiler.Types.Buffer

/-! Refinement of the logical walk to paired vectors and a u64 memo.
We abstract the set implementation by membership and insertion. -/
namespace Blood.Compiler.Types.Walk

variable {δ : Type} [DecidableEq δ] {o : Order} {a : Arena δ}

/-- Compare in the physical buffer. Only nontrivial pairs increment
`spent`; the seventeenth such pair is the first that can enter the set. -/
def drive (a : Arena δ) (o : Order) :
    Nat → Nat → List UInt64 → Buffer o → Option Bool
  | 0, _, _, b => if b.take.isSome then none else some true
  | fuel + 1, spent, keys, b =>
    match b.take with
    | none => some true
    | some ((x, y), rest) =>
      if x = y then drive a o fuel spent keys rest
      else
        let token := pack (key x y)
        if spent + 1 > 16 ∧ token ∈ keys then drive a o fuel (spent + 1) keys rest
        else
          let next := if spent + 1 > 16 then token :: keys else keys
          match expand a.name a.nodes x a.name a.nodes y with
          | none => some false
          | some children => drive a o fuel (spent + 1) next (rest.append children)

theorem childrenFit {x y : Nat} {kids : List Pair} (valid : Closed a.nodes)
    (small : a.nodes.length ≤ 2^32)
    (h : expand a.name a.nodes x a.name a.nodes y = some kids) :
    Every (fun u v => Fits (u, v)) kids := by
  obtain ⟨_, _, pa, qb, _, _, rfl⟩ := expansion h
  intro u v mem
  obtain ⟨_, l, r⟩ := Arena.rows_zip.mp mem
  exact ⟨Nat.lt_of_lt_of_le ((valid _ (List.mem_of_getElem? pa)).2 _ (List.mem_of_getElem? l)) small,
    Nat.lt_of_lt_of_le ((valid _ (List.mem_of_getElem? qb)).2 _ (List.mem_of_getElem? r)) small⟩

/-- The physical machine simulates the comparison walk from any aligned
buffer with representable endpoints and a well-formed memo. -/
theorem drive_eq {fuel spent : Nat} {seen : List Pair} {b : Buffer o}
    (valid : Closed a.nodes) (small : a.nodes.length ≤ 2^32)
    (fit : Every (fun u v => Fits (u, v)) b.pending)
    (cache : ∀ k ∈ seen, Fits k) (inlineEmpty : spent < 16 → seen = []) :
    drive a o fuel spent (seen.map pack) b = run a o fuel (16 - spent) seen b.pending := by
  have take := b.take_pending
  induction fuel generalizing spent seen b with
  | zero =>
    rw [drive, take]
    cases b.take <;> simp [run]
  | succ fuel ih =>
    rw [drive]
    cases read : b.take with
    | none =>
      rw [read] at take
      simp [take, run]
    | some pair =>
      obtain ⟨⟨x, y⟩, rest⟩ := pair
      rw [read] at take
      change b.pending = (x, y) :: rest.pending at take
      rw [take, run.eq_3]
      rw [take, every_cons] at fit
      have hkey := fits_key (x := x) (y := y) fit.1.1 fit.1.2
      by_cases same : x = y
      · simp only [same, true_or, ↓reduceIte]
        exact ih fit.2 cache inlineEmpty rest.take_pending
      simp only [same, false_or, ↓reduceIte, packed_mem cache hkey]
      by_cases hit : key x y ∈ seen
      · have late : spent + 1 > 16 := by
          by_cases early : spent < 16
          · rw [inlineEmpty early] at hit
            contradiction
          · omega
        simp only [hit, late, and_self, ↓reduceIte]
        rw [show 16 - spent = 16 - (spent + 1) by omega]
        exact ih fit.2 cache (by omega) rest.take_pending
      simp only [hit, and_false, ↓reduceIte]
      cases out : expand a.name a.nodes x a.name a.nodes y with
      | none => rfl
      | some children =>
        let new := record (16 - spent) seen x y
        have cache' : ∀ k ∈ new, Fits k := by
          simp only [new, record]
          split
          · exact List.forall_mem_cons.mpr ⟨hkey, cache⟩
          · exact cache
        have empty' : spent + 1 < 16 → new = [] := by
          intro lt
          simp [new, record, inlineEmpty (by omega), show 16 - spent ≠ 0 by omega]
        have inv : Every (fun u v => Fits (u, v)) (rest.append children).pending := by
          rw [Buffer.pending_append, every_add]
          exact ⟨fit.2, childrenFit valid small out⟩
        have sim := ih inv cache' empty' (rest.append children).take_pending
        rw [Buffer.pending_append, show 16 - (spent + 1) = 16 - spent - 1 by omega] at sim
        have mem : new.map pack =
            if spent + 1 > 16 then pack (key x y) :: seen.map pack else seen.map pack := by
          simp only [new, record, show 16 - spent = 0 ↔ spent + 1 > 16 by omega]
          split <;> rfl
        rw [mem] at sim
        exact sim

end Blood.Compiler.Types.Walk
