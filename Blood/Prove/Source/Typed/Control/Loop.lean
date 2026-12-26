import Blood.Prove.Source.Typed.Block

namespace Blood.Prove.Source.Typed.Control

/-- Control results preserve writes on every successful path. Failure,
including a missing import or exhausted loop budget, is separate. -/
inductive Exit (α : Type) where
  /-- Evaluate the next statement. -/
  | normal
  /-- Skip the remainder of the current iteration. -/
  | skip
  /-- Pass a new index to the nearest parameterized loop. -/
  | recur (index : Nat)
  /-- End the nearest loop. -/
  | stop
  /-- Supply a result to the nearest value-producing loop. -/
  | yielded (value : α)
  /-- Leave the entire routine. -/
  | returned (value : α)
deriving DecidableEq

/-- An effect may update the typed environment along with its result. -/
abbrev Outcome (σ α : Type) := Option (Exit α × σ)

variable {α σ τ : Type}

/-- A binding is local to its continuation even on an early return. -/
def unbind (run : Outcome (τ × σ) α) : Outcome σ α :=
  run.map fun (status, _, s) => (status, s)

/-- Execute the next statement only on fallthrough. -/
def thenDo (run : Outcome σ α) (next : σ → Outcome σ α) : Option (Exit α × σ) := do
  match ← run with
  | (.normal, s) => next s
  | (.skip, s) => return (.skip, s)
  | (.recur i, s) => return (.recur i, s)
  | (.stop, s) => return (.stop, s)
  | (.yielded v, s) => return (.yielded v, s)
  | (.returned v, s) => return (.returned v, s)

/-- The loop owns stop and skip. A return always propagates. -/
def resume (run : Outcome σ α) (next : σ → Outcome σ α) : Option (Exit α × σ) := do
  match ← run with
  | (.normal, s) | (.skip, s) => next s
  | (.stop, s) => return (.normal, s)
  | (.yielded _, _) | (.recur _, _) => none
  | (.returned v, s) => return (.returned v, s)

/-- A value loop consumes at most one budget unit per body visit. A
function return crosses the loop without entering its continuation.
A bare break cannot supply a result. -/
def repeatValue (body : σ → Outcome σ α) : Nat → σ → Option (Exit α × σ)
  | 0, _ => none
  | n + 1, s => do
    match ← body s with
    | (.normal, t) | (.skip, t) => repeatValue body n t
    | (.yielded v, t) => return (.yielded v, t)
    | (.returned v, t) => return (.returned v, t)
    | (.stop, _) | (.recur _, _) => none

/-- A parameterized loop in result position rebinds its index only on
an explicit continue with a value. Early returns and breaks both exit
the routine, preserving the final environment. -/
def repeatIndex (body : Nat → σ → Outcome σ α) : Nat → Nat → σ → Option (Exit α × σ)
  | 0, _, _ => none
  | n+1, i, s => do
    match ← body i s with
    | (.recur j, post) => repeatIndex body n j post
    | (.yielded v, post) | (.returned v, post) => return (.returned v, post)
    | (.stop, _) | (.normal, _) | (.skip, _) => none

theorem repeatIndex_mono {body : Nat → σ → Outcome σ α} {n m i : Nat} {s : σ}
    {out : Exit α × σ} (le : n ≤ m) (ok : repeatIndex body n i s = some out) :
    repeatIndex body m i s = some out := by
  induction n generalizing i s m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [repeatIndex] at ok ⊢
      cases step : body i s with
      | none => rw [step] at ok; contradiction
      | some pair =>
        rw [step] at ok
        obtain ⟨flag, post⟩ := pair
        cases flag with
        | recur j => exact ih (i := j) (s := post) (by omega) ok
        | normal | skip | stop | returned | yielded => exact ok

/-- Giving a value loop more iterations cannot change its first result. -/
theorem repeatValue_mono {body : σ → Outcome σ α} {n m : Nat} {s : σ}
    {out : Exit α × σ} (le : n ≤ m) (ok : repeatValue body n s = some out) :
    repeatValue body m s = some out := by
  induction n generalizing m s with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [repeatValue] at ok ⊢
      cases step : body s with
      | none => rw [step] at ok; contradiction
      | some pair =>
        rw [step] at ok
        obtain ⟨flag, post⟩ := pair
        cases flag with
        | normal | skip => exact ih (s := post) (by omega) ok
        | stop | recur | returned | yielded => exact ok

/-- Sized loops use their evaluated bounds rather than a fuel limit. -/
def forRange (body : Nat → σ → Outcome σ α) : Nat → Nat → σ → Outcome σ α
  | _, 0, s => some (.normal, s)
  | i, n + 1, s => resume (body i s) (forRange body (i+1) n)

/-- A range with an else value. The fallback sees the state after the
last iteration and is evaluated only on normal exhaustion of the range. -/
def rangeValue (body : Nat → σ → Outcome σ α) (fallback : σ → Option α) :
    Nat → Nat → σ → Option (Exit α × σ)
  | _, 0, s => do return (.yielded (← fallback s), s)
  | i, n+1, s => do
    match ← body i s with
    | (.normal, t) | (.skip, t) => rangeValue body fallback (i+1) n t
    | (.yielded x, t) => return (.yielded x, t)
    | (.returned x, t) => return (.returned x, t)
    | (.stop, _) | (.recur _, _) => none

/-- Collection values are captured once. -/
def forList (body : τ → σ → Outcome σ α) : List τ → σ → Outcome σ α
  | [], s => some (.normal, s)
  | x :: xs, s => resume (body x s) (forList body xs)

/-- Check the guard before charging an iteration. The final false test
therefore succeeds even with no iterations left. -/
def repeatWhile (test : σ → Option Bool) (body : σ → Outcome σ α) : Nat → σ → Option (Exit α × σ)
  | 0, s => do
    if ← test s then none else return (.normal, s)
  | n + 1, s => do
    if ← test s then resume (body s) (repeatWhile test body n)
    else return (.normal, s)

/-- A pattern guard has three outcomes. A failed read propagates,
a mismatch ends the loop, and a match introduces fresh locals for
this iteration only. The guard is evaluated once per test. -/
def repeatMatch (test : σ → Option (Option τ)) (body : τ → σ → Outcome σ α) :
    Nat → σ → Option (Exit α × σ)
  | 0, s => do
    match ← test s with
    | none => return (.normal, s)
    | some _ => none
  | n+1, s => do
    match ← test s with
    | none => return (.normal, s)
    | some locals => resume (body locals s) (repeatMatch test body n)

/-- Extra iteration budget cannot change a completed execution. -/
theorem repeat_mono {test : σ → Option Bool} {body : σ → Outcome σ α}
    {n m : Nat} {s : σ} {result : Exit α × σ}
    (le : n ≤ m) (h : repeatWhile test body n s = some result) :
    repeatWhile test body m s = some result := by
  induction n generalizing s m with
  | zero =>
    cases m with
    | zero => exact h
    | succ m =>
      rw [repeatWhile] at h
      rw [repeatWhile]
      cases ht : test s with
      | none => rw [ht] at h; contradiction
      | some b =>
        rw [ht] at h
        cases b
        · exact h
        · contradiction
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [repeatWhile] at h
      rw [repeatWhile]
      cases ht : test s with
      | none => rw [ht] at h; contradiction
      | some b =>
        rw [ht] at h
        cases b with
        | false => exact h
        | true =>
          simp only [Option.bind_eq_bind, Option.bind_some, ite_true, resume] at h ⊢
          cases hb : body s with
          | none => rw [hb] at h; contradiction
          | some pair =>
            rw [hb] at h
            obtain ⟨flow, t⟩ := pair
            cases flow with
            | normal | skip => exact ih (s := t) (by omega) h
            | stop | recur | returned | yielded => exact h

end Blood.Prove.Source.Typed.Control
