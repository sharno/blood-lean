import Blood.Prove.Numeric.Elab

/-! Typed locals for numerical Blood routines. The slots hold value types,
so a write replaces one component of a persistent frame. Nested blocks
can change outer slots but cannot export their own local bindings. -/
namespace Blood.Prove.Numeric.Control
open Blood.Surface (Expr Arms Args)

/-- A resolved local with the read and update laws of a single slot. -/
structure Cell (Γ : Context) where
  /-- Type of the closest definition in scope. -/
  type : Kind
  /-- Total projection of a slot of that type. -/
  get : Frame Γ → type.Value
  /-- Replace that slot without changing the shape of the frame. -/
  set : Frame Γ → type.Value → Frame Γ
  /-- The new value is immediately observable. -/
  reads : ∀ env x, get (set env x) = x
  /-- Writing the old value leaves the entire frame unchanged. -/
  identity : ∀ env, set env (get env) = env
  /-- Repeated writes affect a single slot. -/
  overwrite : ∀ env x y, set (set env x) y = set env y

namespace Cell

variable {Γ : Context}

private def head (name : String) (t : Kind) (rest : Context) : Cell ((name, t) :: rest) :=
  ⟨t, Prod.fst, fun f x => (x, f.2), fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

private def lift (name : String) (t : Kind) (c : Cell Γ) : Cell ((name, t) :: Γ) where
  type := c.type
  get f := c.get f.2
  set f x := (f.1, c.set f.2 x)
  reads _ _ := c.reads _ _
  identity f := by simp [c.identity]
  overwrite _ _ _ := by simp [c.overwrite]

/-- Locals shadow earlier slots of the same name. -/
def find (name : String) : (scope : Context) → Option (Cell scope)
  | [] => none
  | (key, t) :: rest =>
    if name = key then some (head key t rest)
    else (find name rest).map (lift key t)

/-- An assignment target read as a value. -/
def reader (c : Cell Γ) : Term Γ := ⟨c.type, fun f => some (c.get f)⟩

/-- Assignment and ordinary expression lookup use the same binding. -/
theorem lookup (name : String) (scope : Context) :
    resolve name scope = (find name scope).map reader := by
  induction scope with
  | nil => rfl
  | cons slot rest ih =>
    rcases slot with ⟨key, t⟩
    simp only [resolve, find, ih]
    split
    · rfl
    · cases find name rest <;> rfl

/-- A write leaves each differently named local unchanged. -/
theorem separate {x y : String} {a b : Cell Γ} (different : x ≠ y)
    (ha : find x Γ = some a) (hb : find y Γ = some b)
    (env : Frame Γ) (v : a.type.Value) : b.get (a.set env v) = b.get env := by
  induction Γ with
  | nil => contradiction
  | cons slot rest ih =>
    rcases slot with ⟨key, t⟩
    rw [find] at ha hb
    split at ha <;> split at hb
    · exact False.elim (different (by subst x y; rfl))
    · cases ha
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hb
      rfl
    · cases hb
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ha
      rfl
    · obtain ⟨_, front, rfl⟩ := Option.map_eq_some_iff.mp ha
      obtain ⟨_, back, rfl⟩ := Option.map_eq_some_iff.mp hb
      exact ih front back env.2 v

end Cell

/-- Discard only the locals introduced on entry to a block. -/
def pop {Γ : Context} : (locals : Context) → Frame (locals ++ Γ) → Frame Γ
  | [], env => env
  | (_, _) :: more, (_, rest) => pop more rest

theorem pop_prepend {Γ front : Context} (locals : Frame front) (env : Frame Γ) :
    pop front (prepend locals env) = env := by
  induction front with
  | nil => rfl
  | cons slot tail ih =>
    rcases slot with ⟨name, k⟩
    exact ih locals.2

end Blood.Prove.Numeric.Control
