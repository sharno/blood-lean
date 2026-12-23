import Blood.Prove.Numeric.Control.Action

namespace Blood.Prove.Numeric.Control
open Blood.Surface (Expr Arms Args)

/-- A condition with scoped bindings. Primitive failure, an ordinary
false condition and success with bindings are distinct outcomes. -/
structure Test (Γ : Context) where
  /-- Bindings available on the success path. -/
  names : Context
  /-- The test itself cannot write any bindings. -/
  eval : Frame Γ → Option (Option (Frame names))

namespace Test
variable {Γ : Context} {r : Kind} {k : Option Kind}

/-- A condition formed by matching a value. -/
def matchesValue {t : Kind} (term : Code Γ t) (pat : Pattern t) : Test Γ :=
  ⟨pat.names, fun env => (term env).map pat.extract⟩

/-- The subcondition on the right can read the left condition's bindings.
The newest bindings go first in a frame. -/
def both (a : Test Γ) (b : Test (a.names ++ Γ)) : Test Γ :=
  ⟨b.names ++ a.names, fun env => do
    let some left ← a.eval env | return none
    return (← b.eval (prepend left env)).map fun right => prepend right left⟩

theorem short_circuit (a : Test Γ) (b : Test (a.names ++ Γ)) {env : Frame Γ}
    (failed : a.eval env = some none) : (a.both b).eval env = some none := by
  simp [both, failed]

theorem stopped (a : Test Γ) (b : Test (a.names ++ Γ)) {env : Frame Γ}
    (failed : a.eval env = none) : (a.both b).eval env = none := by
  simp [both, failed]

/-- The false branch of a condition sees no bindings from that condition. -/
def branchOn (test : Test Γ) (yes : Action (test.names ++ Γ) r k)
    (no : Action Γ r k) : Action Γ r k :=
  fun env next => (test.eval env).bind fun accepted =>
    match accepted with
    | none => no env next
    | some locals => yes (prepend locals env) fun after => next (pop test.names after)

end Test

/-- An unguarded match arm which may update locals or return. -/
structure Row (Γ : Context) (r : Kind) (k : Option Kind) (t : Kind) where
  /-- The constructor and the fields it binds. -/
  pattern : Pattern t
  /-- Code typed under the extended context. -/
  body : Action (pattern.names ++ Γ) r k

namespace Row

variable {Γ : Context} {r t : Kind} {k : Option Kind}

/-- Coverage is independent of the values in a constructor's fields. -/
def allCases (rows : List (Row Γ r k t)) : Bool :=
  (forms t).all (fun f => rows.any (fun row => row.pattern.covers f))

/-- A matching arm stops dispatch even if its evaluation fails. -/
def attempt (v : t.Value) (env : Frame Γ) (next : Next Γ r k) (row : Row Γ r k t) :
    Option (Option r.Value) :=
  (row.pattern.extract v).map fun xs =>
    row.body (prepend xs env) fun after => next (pop row.pattern.names after)

theorem no_miss {rows : List (Row Γ r k t)} (ok : allCases rows)
    (v : t.Value) (env : Frame Γ) (next : Next Γ r k) :
    (rows.findSome? (attempt v env next)).isSome := by
  obtain ⟨row, member, valid⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp ok _ (form_mem t v))
  rw [← row.pattern.exactShape] at valid
  have picked : (attempt v env next row).isSome := by simpa [attempt] using valid
  clear ok
  induction rows with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.findSome?_cons]
    cases h : attempt v env next first with
    | some result => rfl
    | none =>
      rcases List.mem_cons.mp member with eq | more
      · subst first
        rw [h] at picked
        contradiction
      · exact ih more

/-- Match once, then run the first selected row. -/
def dispatch (term : Code Γ t) (rows : List (Row Γ r k t)) : Action Γ r k :=
  fun env next => (term env).bind fun v => (rows.findSome? (attempt v env next)).join

end Row

end Blood.Prove.Numeric.Control
