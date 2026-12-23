import Blood.Prove.Source.Typed.Block

/-! Mutable first-order procedures. Reads are ordinary typed terms.
Every mutation names a resolved local, with the element type determined
by the vector or the specific indexed field. There is no untyped update
operation. -/
namespace Blood.Prove.Source.Typed

/-- Mutable vocabulary extending a read-only language. -/
structure Effects (L : Language) where
  /-- Vector kind at each element type. -/
  vec : L.Kind → L.Kind
  /-- Indexed l-values with base kind and value kind. -/
  Target : L.Kind → L.Kind → Type
  /-- Recover the left side of an indexed assignment. -/
  target : {a b : L.Kind} → Target a b → Surface.Expr → Surface.Expr → Surface.Expr

variable {L : Language}

/-- Interpretation of vectors and indexed writes. -/
structure Mutable (E : Effects L) extends Meaning L where
  /-- Read the vector in iteration order. -/
  items : {k : L.Kind} → Value (E.vec k) → List (Value k)
  /-- Rebuild the vector after a mutation. -/
  vector : {k : L.Kind} → List (Value k) → Value (E.vec k)
  /-- A bad write, including out-of-bounds indexing, fails. -/
  update : {a b : L.Kind} → E.Target a b → Value a → Nat → Value b → Option (Value a)

/-- The control result of one statement. -/
inductive Flow where
  /-- Fall through to the next statement. -/
  | normal
  /-- Exit the nearest enclosing loop. -/
  | stop
deriving DecidableEq

/-- Control and the new state. A failed computation has no output. -/
abbrev Result (α : Type) := Option (Flow × α)

/-- Discard a block-local value on both normal and early exit. -/
def unbind {α β : Type} (r : Result (α × β)) : Result β :=
  r.map fun (flow, _, env) => (flow, env)

/-- Run the rest of a sequence only after normal completion. -/
def follow {α : Type} (r : Result α) (next : α → Result α) : Option (Flow × α) := do
  match ← r with
  | (.normal, s) => next s
  | (.stop, s) => return (.stop, s)

/-- For a collection loop, values are captured before execution. -/
def each {α β : Type} (step : β × α → Result (β × α)) : List β → α → Option (Flow × α)
  | [], s => some (.normal, s)
  | x :: xs, s => do
    match ← step (x, s) with
    | (.normal, _, next) => each step xs next
    | (.stop, _, next) => return (.normal, next)

/-- Pre-test loop with a bound on successful iterations. A false guard
still exits at zero fuel. Exhaustion on a true guard fails. -/
def loop {α : Type} (test : α → Option Bool) (step : α → Result α) :
    Nat → α → Option (Flow × α)
  | 0, s => do
    if ← test s then none else return (.normal, s)
  | fuel+1, s => do
    if ← test s then
      match ← step s with
      | (.normal, next) => loop test step fuel next
      | (.stop, next) => return (.normal, next)
    else return (.normal, s)

/-- Check that the bound never changes the value of a successful execution. -/
theorem loop_mono {α : Type} {test : α → Option Bool} {step : α → Result α}
    {s : α} {result : Flow × α} {n m : Nat} (ok : loop test step n s = some result)
    (le : n ≤ m) : loop test step m s = some result := by
  induction n generalizing s m with
  | zero =>
    cases m with
    | zero => exact ok
    | succ m =>
      simp only [loop] at ok ⊢
      cases read : test s with
      | none => simp [read] at ok
      | some b => cases b <;> simp_all
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [loop] at ok ⊢
      cases read : test s with
      | none => simp [read] at ok
      | some b =>
        cases b with
        | false => simpa [read] using ok
        | true =>
          simp only [read, Option.bind_eq_bind, Option.bind_some, ite_true] at ok ⊢
          cases stepped : step s with
          | none => simp [stepped] at ok
          | some pair =>
            rw [stepped, Option.bind_some] at ok
            rcases pair with ⟨flow, next⟩
            cases flow with
            | normal => exact ih ok (by omega)
            | stop => exact ok

end Blood.Prove.Source.Typed
