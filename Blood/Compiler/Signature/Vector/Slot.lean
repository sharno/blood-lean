import Blood.Compiler.Signature.Code.Position

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- Mutable locations are names paired with their lexical resolution.
A shadowing declaration cannot be ignored. -/
structure Slot (Γ : Scope) (k : Kind) where
  /-- Lexical name. -/
  name : String
  /-- Type and position of the binding. -/
  ref : Ref name k Γ

variable {Γ : Scope} {k : Kind}

/-- Resolve the reference once, when building the checked program. -/
def slot (name : String) (ok : (resolve name k Γ).isSome = true := by rfl) :
    Slot Γ k := ⟨name, (resolve name k Γ).get ok⟩

/-- The complete environment of a statement. -/
abbrev Env := Environment Code.Value

/-- A reference is usable as a value. -/
def Slot.get (s : Slot Γ k) (env : Env Γ) : Code.Value k := s.ref.get env

/-- All other local slots are preserved by a write. -/
def Slot.set (s : Slot Γ k) (value : Code.Value k) (env : Env Γ) : Env Γ :=
  s.ref.set value env

@[simp] theorem Slot.get_set (s : Slot Γ k) (value : Code.Value k) (env : Env Γ) :
    s.get (s.set value env) = value := Ref.get_set ..

/-- The vacant record used by both compiler procedures. This is an
ordinary path and may also occur as real input. No test inspects the
record to distinguish an empty slot. -/
def vacant : ParamPath := ⟨0, []⟩

/-- Checked read followed by replacement. -/
def exchange (xs : List ParamPath) (i : Nat) (p : ParamPath) :
    Option (ParamPath × List ParamPath) := do
  let old ← xs[i]?
  return (old, xs.set i p)

theorem exchange_at {xs : List ParamPath} {i : Nat} {old : ParamPath}
    (read : xs[i]? = some old) (p : ParamPath) : exchange xs i p = some (old, xs.set i p) := by
  rw [exchange, read]
  rfl

/-- Obtaining a path for a write is either a clone, a consuming read
of a temporary, or a move out of another element via replacement. -/
inductive Supply (Γ : Scope) where
  /-- Explicit clone call. -/
  | clone (path : Code.Term Γ .path)
  /-- A consumed slot cannot be read a second time. -/
  | move (src : Slot Γ .transfer)
  /-- Read the old path while installing the vacant record. -/
  | take (src : Slot Γ .paths) (index : Code.Term Γ .size)

/-- Spelling of the generic replacement call with its type argument. -/
def replaceCall (src : Slot Γ .paths) (i : Code.Term Γ .size) (p : Expr) : Expr :=
  .call (.typeArgs (.field (.field (.var "std") "mem") "replace") [Code.spell .path])
    (.cons (.byMut (.index (.var src.name) i.erase)) (.cons p .nil))

/-- All fields and numeric widths of the dummy value. -/
def vacantSyntax : Expr :=
  .record (.field (.var "blood") "ParamPath")
    (.cons "input" (.number "0u32") (.cons "steps" (.vector .nil) .nil))

/-- Recover all explicit move and clone operations. -/
def Supply.erase : Supply Γ → Expr
  | .clone x => .call (.field x.erase "clone") .nil
  | .move src => .byMove (.var src.name)
  | .take src i => replaceCall src i vacantSyntax

/-- Compute a fresh path together with the remaining environment.
The temporary kind has no pure expression that reveals its contents. -/
def Supply.run (eq : Equality) (lib : Calls) :
    Supply Γ → Env Γ → Option (ParamPath × Env Γ)
  | .clone x, env => do return (← x.eval (meaning eq lib) env, env)
  | .move src, env => do return (← src.get env, src.set none env)
  | .take src i, env => do
    let (old, after) ← exchange (src.get env) (← i.eval (meaning eq lib) env) vacant
    return (old, src.set after env)

theorem move_once (eq : Equality) (lib : Calls) (s : Slot Γ .transfer)
    (env next : Env Γ) (x : ParamPath)
    (moved : (Supply.move s).run eq lib env = some (x, next)) :
    (Supply.move s).run eq lib next = none := by
  cases h : s.get env <;> simp [Supply.run, h] at moved
  rw [← moved.2]
  simp [Supply.run]

end Blood.Compiler.Signature.Vector
