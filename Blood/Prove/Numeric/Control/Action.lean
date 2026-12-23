import Blood.Prove.Numeric.Control.Cell

/-! A typed continuation semantics for blocks. Early returns skip the
continuation, including the remainder of an enclosing initializer or arm.
Only the selected path can encounter a failed primitive. -/
namespace Blood.Prove.Numeric.Control
open Blood.Surface (Expr Arms Args)

/-- A statement leaves the next action a frame. An expression also
leaves one value of the expected type. -/
abbrev Output : Option Kind → Type
  | none => Unit
  | some k => k.Value

/-- The code to resume on a normal exit from a block. -/
abbrev Next (Γ : Context) (r : Kind) (k : Option Kind) :=
  Frame Γ → Output k → Option r.Value

/-- Code in a function returning r, with a normal exit of type k. -/
abbrev Action (Γ : Context) (r : Kind) (k : Option Kind) :=
  Frame Γ → Next Γ r k → Option r.Value

variable {Γ : Context} {r t : Kind} {k : Option Kind}

/-- A pure expression turned into a block. -/
def value (term : Code Γ t) : Action Γ r (some t) :=
  fun env next => (term env).bind (next env)

/-- Only an effect can precede another block in a sequence. -/
def thenDo (first : Action Γ r none) (tail : Action Γ r k) : Action Γ r k :=
  fun env next => first env fun frame _ => tail frame next

/-- The left-hand side was resolved before this action was constructed. -/
def store (slot : Cell Γ) (rhs : Code Γ slot.type) : Action Γ r none :=
  fun env next => (rhs env).bind fun x => next (slot.set env x) ()

/-- A new local is visible exactly up to the normal or early exit. -/
def localValue (name : String) (init : Action Γ r (some t))
    (tail : Action ((name, t) :: Γ) r k) : Action Γ r k :=
  fun env next => init env fun frame x => tail (x, frame) fun after => next after.2

/-- A return in a nested block ignores the normal continuation. -/
def leave (result : Action Γ r (some r)) : Action Γ r k :=
  fun env _ => result env fun _ x => some x

/-- Run the outermost block. The final expression is an implicit return. -/
def run (body : Action Γ r (some r)) : Code Γ r :=
  fun env => body env fun _ x => some x

/-- Only the chosen branch executes. -/
def choose (test : Code Γ .bool) (yes no : Action Γ r k) : Action Γ r k :=
  fun env next => (test env).bind fun ok =>
    if ok then yes env next else no env next

/-- Destructure the subject in the success branch. A mismatch does
not install the bindings in the other branch. -/
def select (term : Code Γ t) (pat : Pattern t)
    (yes : Action (pat.names ++ Γ) r k) (no : Action Γ r k) : Action Γ r k :=
  fun env next => (term env).bind fun x =>
    match pat.extract x with
    | none => no env next
    | some locals => yes (prepend locals env) fun after => next (pop pat.names after)

/-- Continuations respect the lexical scope of the normal branch. -/
theorem local_value (name : String) (init : Code Γ t)
    (tail : Action ((name, t) :: Γ) r k) (env : Frame Γ) (next : Next Γ r k) :
    localValue name (value init) tail env next =
      (init env).bind fun x => tail (x, env) fun after => next after.2 := rfl

theorem then_leave (result : Action Γ r (some r)) (tail : Action Γ r k)
    (env : Frame Γ) (next : Next Γ r k) :
    thenDo (leave result) tail env next = run result env := rfl

theorem read_write (slot : Cell Γ) (v : slot.type.Value) (env : Frame Γ) :
    run (thenDo (store slot (fun _ => some v)) (value slot.reader.run)) env = some v := by
  change some (slot.get (slot.set env v)) = some v
  rw [slot.reads]

/-- Joining two paths that differ in one assignment needs just one
conditional expression for that value. The continuation may return early. -/
theorem if_store (slot : Cell Γ) (test : Bool) (x : slot.type.Value)
    (tail : Action Γ r k) (env : Frame Γ) (next : Next Γ r k) :
    thenDo (choose (fun _ => some test) (store slot (fun _ => some x))
      (fun f n => n f ())) tail env next =
      tail (slot.set env (if test then x else slot.get env)) next := by
  cases test
  · simp only [Bool.false_eq_true, ↓reduceIte, slot.identity]
    rfl
  · rfl

end Blood.Prove.Numeric.Control
