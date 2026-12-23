import Blood.Compiler.Types.Orbit

/-! Total correctness of a warm-up and Floyd's cycle detection on a
partial successor relation. Only the sources of edges need to be in range. -/
namespace Blood.Compiler.Types.Floyd

/-- A terminal position or an infinite sequence of edges. -/
inductive End where
  /-- The first position without a successor. -/
  | stop (id : Nat)
  /-- The path never reaches a terminal position. -/
  | cycle
deriving DecidableEq

/-- Exact meaning of a returned outcome. -/
def Reaches (f : Nat → Option Nat) (start : Nat) : End → Prop
  | .stop z => ∃ i, point f start i = z ∧ f z = none
  | .cycle => ∀ i, f (point f start i) ≠ none

variable {f : Nat → Option Nat} {x y n : Nat} {u v : End}

theorem unique (p : Reaches f x u) (q : Reaches f x v) : u = v := by
  cases u <;> cases v <;> simp only [Reaches] at *
  · obtain ⟨i, rfl, left⟩ := p
    obtain ⟨j, rfl, right⟩ := q
    cases Nat.le_total i j with
    | inl le => rw [stationary left le]
    | inr le => rw [stationary right le]
  · obtain ⟨i, rfl, last⟩ := p
    exact False.elim (q i last)
  · obtain ⟨i, rfl, last⟩ := q
    exact False.elim (p i last)

theorem prepend (edge : f x = some y) (found : Reaches f y u) : Reaches f x u := by
  cases u with
  | stop z =>
    obtain ⟨i, eq, last⟩ := found
    exact ⟨i + 1, (point_step edge i).trans eq, last⟩
  | cycle =>
    intro i
    cases i with
    | zero => simp [point, edge]
    | succ j => rw [point_step edge]; exact found j

/-- The fast cursor moves twice, checking each position. The slow
cursor moves once. Equality is tested only after all three edges. -/
def race (f : Nat → Option Nat) : Nat → Nat → Nat → Option End
  | 0, _, _ => none
  | fuel + 1, slow, fast =>
    match f fast with
    | none => some (.stop fast)
    | some fast₁ =>
      match f fast₁ with
      | none => some (.stop fast₁)
      | some fast₂ =>
        match f slow with
        | none => some (.stop slow)
        | some slow₁ =>
          if slow₁ = fast₂ then some .cycle else race f fuel slow₁ fast₂

/-- First follow as many inline links as possible. -/
def peel (f : Nat → Option Nat) (capacity : Nat) : Nat → Nat → Option End
  | 0, start => race f (capacity + 1) start start
  | warm + 1, start =>
    match f start with
    | none => some (.stop start)
    | some child => peel f capacity warm child

/-- The two cursors have completed `t` full iterations without stopping. -/
private structure Running (f : Nat → Option Nat) (x t : Nat) : Prop where
  followed : ∀ i < t + t, f (point f x i) ≠ none
  distinct : ∀ i, 0 < i → i ≤ t → point f x i ≠ point f x (i + i)

/-- All positions with an outgoing edge fit in the given table. -/
def Bounded (f : Nat → Option Nat) (n : Nat) : Prop := ∀ x, f x ≠ none → x < n

private theorem race_done (bound : Bounded f n) (fuel t : Nat) (room : n < fuel + t)
    (live : Running f x t) : ∃ result, race f fuel (point f x t) (point f x (t + t)) =
      some result ∧ Reaches f x result := by
  induction fuel generalizing t with
  | zero =>
    have inside : ∀ i ≤ n, point f x i < n :=
      fun i lt => bound _ (live.followed i (by omega))
    obtain ⟨i, pos, le, met⟩ := meeting inside
    exact False.elim (live.distinct i pos (by omega) met)
  | succ fuel ih =>
    rw [race]
    cases first : f (point f x (t + t)) with
    | none => exact ⟨.stop _, rfl, t + t, rfl, first⟩
    | some a =>
      have one : point f x (t + t + 1) = a := by simp [point, first]
      simp only
      cases second : f a with
      | none => exact ⟨.stop a, rfl, t + t + 1, one, second⟩
      | some b =>
        have two : point f x (t + 1 + (t + 1)) = b := by
          rw [show t + 1 + (t + 1) = t + t + 1 + 1 by omega]
          simp only [point.eq_2 f x (t + t + 1), one, second, Option.getD_some]
        simp only
        cases slow : f (point f x t) with
        | none => exact ⟨.stop _, rfl, t, rfl, slow⟩
        | some c =>
          have three : point f x (t + 1) = c := by simp [point, slow]
          have ran : ∀ i < t + 1 + (t + 1), f (point f x i) ≠ none := by
            intro i before
            by_cases prev : i < t + t
            · exact live.followed i prev
            rcases show i = t + t ∨ i = t + t + 1 by omega with rfl | rfl
            · simp [first]
            · simp [one, second]
          by_cases eq : c = b
          · have met := three.trans (eq.trans two.symm)
            exact ⟨.cycle, by simp [eq], endless met (by omega) ran⟩
          · have diff : ∀ i, 0 < i → i ≤ t + 1 → point f x i ≠ point f x (i + i) := by
              intro i pos hi
              by_cases earlier : i ≤ t
              · exact live.distinct i pos earlier
              · rw [show i = t + 1 by omega, three, two]
                exact eq
            simpa only [eq, ↓reduceIte, three, two] using
              ih (t + 1) (by omega) ⟨ran, diff⟩

theorem terminates (bound : Bounded f n) (warm x : Nat) :
    ∃ result, peel f n warm x = some result ∧ Reaches f x result := by
  induction warm generalizing x with
  | zero =>
    exact race_done (x := x) bound (n + 1) 0 (by omega) ⟨by omega, by omega⟩
  | succ warm ih =>
    rw [peel]
    cases step : f x with
    | none => exact ⟨.stop x, rfl, 0, rfl, step⟩
    | some y =>
      obtain ⟨r, ok, p⟩ := ih y
      exact ⟨r, ok, prepend step p⟩

/-- Exact characterization for all warm-up lengths, including zero. -/
theorem peel_iff (bound : Bounded f n) (warm : Nat) :
    peel f n warm x = some u ↔ Reaches f x u := by
  obtain ⟨v, answer, pv⟩ := terminates bound warm x
  rw [answer, Option.some.injEq]
  exact ⟨fun eq => eq ▸ pv, unique pv⟩

end Blood.Compiler.Types.Floyd
