import Blood.Prove.Interval.Arithmetic

namespace Blood.Prove.Interval

variable {a b out : Span} {x y cap : Nat} {op : Arith} {policy : Policy}

/-- Reject all inverted inputs. -/
theorem inverted (bad : a.lo > a.hi ∨ b.lo > b.hi) :
    arith op a b cap policy = none := by
  simp [arith, bad]

/-- A strict answer exists exactly when all concrete pairs are safe.
Both of the output endpoints are actual results. -/
theorem strict_exact (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    arith op a b cap .strict = some out ↔
      op.Total a b cap ∧ out = endpoints a b op := by
  simp only [arith, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb,
    or_self, ↓reduceIte]
  split
  · rename_i ok
    simp [((allows_iff ha hb).mp ok), eq_comm]
  · rename_i bad
    simp [mt (allows_iff ha hb).mpr bad]

/-- The endpoint image is the least interval covering all returned
results when the strict transfer succeeds. -/
theorem strict_least {other : Span} (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi)
    (accepted : arith op a b cap .strict = some out)
    (covers : ∀ x y, a.Holds x → b.Holds y → other.Holds (op.value x y)) :
    out.Inside other := by
  have eq := ((strict_exact ha hb).mp accepted).2
  obtain ⟨⟨_, _, al, bl, lo⟩, ⟨_, _, ah, bh, hi⟩⟩ := attain ha hb op
  have low := covers _ _ al bl
  have high := covers _ _ ah bh
  rw [lo, ← eq] at low
  rw [hi, ← eq] at high
  exact fun _ h => ⟨Nat.le_trans low.1 h.1, Nat.le_trans h.2 high.2⟩

/-- The implementation clamps the lower product at the type limit.
Addition instead saturates its lower endpoint at the full word limit.
For subtraction, the natural difference already lies within a word. -/
def loLimit (cap : Nat) : Arith → Nat
  | .add | .sub => ceiling
  | .mul => cap

theorem saturated_eq (ha : a.Good ceiling) (hb : b.Good ceiling)
    (limit : cap ≤ ceiling) :
    arith op a b cap .saturating =
      range (min (endpoints a b op).lo (loLimit cap op)) (min (endpoints a b op).hi cap) := by
  simp only [arith, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr ha.1, Nat.not_lt.mpr hb.1,
    or_self, ↓reduceIte]
  cases op with
  | add =>
    simp only [saturated, endpoints, loLimit, satAdd_eq ha.2 hb.2,
      satAdd_eq (Nat.le_trans ha.1 ha.2) (Nat.le_trans hb.1 hb.2)]
    congr 1
    split <;> omega
  | sub =>
    have bound := ha.2
    have valid := ha.1
    simp only [saturated, endpoints, loLimit, satSub_eq]
    congr 1
    · omega
    · split <;> omega
  | mul => simp [saturated, endpoints, loLimit]

/-- A concrete pair whose mathematical result fits survives either
transfer whenever a strict result exists. The saturating transfer also
retains it when some other pairs trap. -/
theorem surviving (ha : a.Good ceiling) (hb : b.Good ceiling) (limit : cap ≤ ceiling)
    (left : a.Holds x) (right : b.Holds y) (fits : op.Fits cap x y) :
    Contains (arith op a b cap .saturating) (op.value x y) := by
  rw [saturated_eq ha hb limit, range_exact]
  have bounds := endpoint_bounds (op := op) left right
  exact ⟨Nat.le_trans (Nat.min_le_left ..) bounds.1, Nat.le_min.mpr ⟨bounds.2, fits.2⟩⟩

/-- Successful transfers always produce a well-formed interval in range. -/
theorem arith_good (ha : a.Good ceiling) (hb : b.Good ceiling) (limit : cap ≤ ceiling)
    (ok : arith op a b cap policy = some out) : out.Good cap := by
  cases policy with
  | strict =>
    obtain ⟨all, rfl⟩ := (strict_exact ha.1 hb.1).mp ok
    obtain ⟨x, y, left, right, eq⟩ := (attain ha.1 hb.1 op).2
    have upper := (all x y left right).2
    have lower := (endpoint_bounds (op := op) left right).1
    rw [eq] at upper lower
    exact ⟨lower, upper⟩
  | saturating =>
    rw [saturated_eq ha hb limit, range] at ok
    split at ok <;> try contradiction
    cases ok
    exact ⟨Nat.le_of_not_lt (by assumption), Nat.min_le_right ..⟩

/-- Every nontrapping execution is enclosed. -/
theorem arith_holds (ha : a.Good ceiling) (hb : b.Good ceiling) (limit : cap ≤ ceiling)
    (ok : arith op a b cap policy = some out)
    (left : a.Holds x) (right : b.Holds y) (fits : op.Fits cap x y) :
    out.Holds (op.value x y) := by
  cases policy with
  | strict =>
    rw [((strict_exact ha.1 hb.1).mp ok).2]
    exact endpoint_bounds left right
  | saturating =>
    have held := surviving ha hb limit left right fits
    rwa [ok, contains_some] at held

end Blood.Prove.Interval
