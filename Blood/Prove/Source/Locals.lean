/-! A typed environment shared by the numeric witness and graph programs.
Both rendered names and execution refer to the same lexical binding. -/
namespace Blood.Prove.Source

variable {K : Type}

/-- A reference includes evidence that the local is in scope. A nearer
binding of the same name cannot be skipped. -/
inductive Ref (name : String) (t : K) : List (String × K) → Type where
  /-- The first binding matches. -/
  | head {Γ} : Ref name t ((name, t) :: Γ)
  /-- Look under an unrelated binding. -/
  | tail {Γ other u} (apart : other ≠ name) (rest : Ref name t Γ) :
      Ref name t ((other, u) :: Γ)

/-- Resolve one name, failing also when it has the wrong type. -/
def resolve [DecidableEq K] (name : String) (t : K) : (Γ : List (String × K)) → Option (Ref name t Γ)
  | [] => none
  | (other, u) :: Γ =>
    if same : other = name then
      if typed : u = t then some (same.symm ▸ typed.symm ▸ Ref.head) else none
    else (resolve name t Γ).map (.tail same)

/-- A stack with a value of exactly the indicated type at every depth. -/
abbrev Environment (value : K → Type) : List (String × K) → Type
  | [] => Unit
  | (_, t) :: Γ => value t × Environment value Γ

variable {value : K → Type} {Γ : List (String × K)} {name : String} {t : K}

/-- Read a resolved variable. -/
def Ref.get {Γ : List (String × K)} : Ref name t Γ → Environment value Γ → value t
  | .head, env => env.1
  | .tail _ rest, env => rest.get env.2

/-- Assign a variable without affecting the other slots. -/
def Ref.set {Γ : List (String × K)} : Ref name t Γ → value t → Environment value Γ → Environment value Γ
  | .head, v, env => (v, env.2)
  | .tail _ rest, v, env => (env.1, rest.set v env.2)

@[simp] theorem Ref.get_set (ref : Ref name t Γ) (v : value t) (env : Environment value Γ) :
    ref.get (ref.set v env) = v := by
  induction ref with
  | head => rfl
  | tail _ _ ih => exact ih env.2

/-- Updating a named cell leaves every other resolved name unchanged,
including names that appear below the changed one in the environment. -/
theorem Ref.get_other {other : String} {u : K} (r : Ref name t Γ)
    (w : Ref other u Γ) (diff : name ≠ other) (v : value u) (env : Environment value Γ) :
    r.get (w.set v env) = r.get env := by
  induction r with
  | head =>
    cases w with
    | head => contradiction
    | tail => rfl
  | tail _ _ ih =>
    cases w with
    | head => rfl
    | tail _ rest => exact ih rest env.2

end Blood.Prove.Source
