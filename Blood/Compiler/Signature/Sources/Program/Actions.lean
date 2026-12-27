import Blood.Compiler.Signature.Sources.Program.Language

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)

/-- The four mutable calls used by these routines, each with its
own parameter shapes and returned mutations. -/
structure Imports where
  /-- sg_sort_source. -/
  distribute : Origin → Groups → Option Groups := fun _ _ => none
  /-- sg_canonicalize_storage. -/
  storage : Origins → Option Origins := fun _ => none
  /-- sg_canonicalize_paths. -/
  paths : Mode → List ParamPath → Option (List ParamPath) := fun _ _ => none
  /-- sg_note_sources. -/
  merge : List Origin → List Origin → Option (List Origin) := fun _ _ => none

/-- The five mutable parameters of sg_sort_source. Their fixed names
rule out aliasing between the destinations. -/
structure Bins (Γ : Scope) where
  /-- Storage output. -/
  storage : Ref "storage" Kind.paths Γ
  /-- Held output. -/
  held : Ref "held" Kind.paths Γ
  /-- TypeSlot output. -/
  slots : Ref "type_slots" Kind.paths Γ
  /-- CallableEnv output. -/
  captures : Ref "call_envs" Kind.paths Γ
  /-- ScopedService output. -/
  services : Ref "services" Kind.services Γ

variable {Γ : Scope} {k : Kind}

/-- Resolve a mutation destination in the statement's immediate scope. -/
def ref (name : String) (ok : (resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (resolve name k Γ).get ok

/-- Read all five arguments before entering a mutable call. -/
def Bins.get (b : Bins Γ) (env : Env Γ) : Groups :=
  ⟨⟨b.storage.get env, b.held.get env⟩, b.slots.get env, b.captures.get env, b.services.get env⟩

/-- Return the five results into the caller's resolved places. -/
def Bins.set (b : Bins Γ) (g : Groups) (env : Env Γ) : Env Γ :=
  b.services.set g.services (b.captures.set g.captures
    (b.slots.set g.slots (b.held.set g.args.held (b.storage.set g.args.storage env))))

/-- Typed vector operations and mutable calls. -/
inductive Op (Γ : Scope) : Option Kind → Type where
  /-- The unit expression in the copied bound arm. -/
  | unitValue : Op Γ none
  /-- Append the value of an expression. -/
  | push {a b name} (elem : Element a b) (dst : Ref name a Γ) (x : Term Γ b) : Op Γ none
  /-- Route one origin. -/
  | distribute (x : Term Γ .origin) (bins : Bins Γ) : Op Γ none
  /-- Run storage compaction with the current held vector. -/
  | storage (own : Ref "storage" Kind.paths Γ) (held : Ref "held" Kind.paths Γ) : Op Γ none
  /-- Compact the selected partition in the supplied mode. -/
  | paths {name} (dst : Ref name Kind.paths Γ) (m : Mode) : Op Γ none
  /-- Sort service numbers. -/
  | sort (dst : Ref "services" Kind.services Γ) : Op Γ none
  /-- Collapse nearby equal service numbers. -/
  | dedup (dst : Ref "services" Kind.services Γ) : Op Γ none
  /-- Call the full procedure on a batch of one. -/
  | merge (dst : Ref "srcs" Kind.origins Γ) (xs : Term Γ .origins) : Op Γ none

private def mutArg (name : String) : Expr := .byMut (.var name)

/-- Recover exact argument order and each mutable marker. -/
def Op.erase : {r : Option Kind} → Op Γ r → Expr
  | _, .unitValue => .unitValue
  | _, @Op.push _ _ _ name _ _ x => .call (.field (.var name) "push") (.cons x.erase .nil)
  | _, .distribute x _ => .call (.var "sg_sort_source") (.cons x.erase
      (.cons (mutArg "storage") (.cons (mutArg "held") (.cons (mutArg "type_slots")
        (.cons (mutArg "call_envs") (.cons (mutArg "services") .nil))))))
  | _, .storage _ _ => .call (.var "sg_canonicalize_storage")
      (.cons (mutArg "storage") (.cons (mutArg "held") .nil))
  | _, @Op.paths _ name _ m => .call (.var "sg_canonicalize_paths")
      (.cons (mutArg name) (.cons (.var (if Code.throughFlag m then "true" else "false")) .nil))
  | _, .sort _ => .call (.field (.var "services") "sort") .nil
  | _, .dedup _ => .call (.field (.var "services") "dedup") .nil
  | _, .merge _ xs => .call (.var "sg_note_sources") (.cons (mutArg "srcs") (.cons xs.erase .nil))

/-- Command vocabulary for the merge. -/
abbrev actions : Actions language where
  Element := Element
  Optional := fun _ _ => Empty
  Op := Op
  erase := Op.erase

/-- Append to the correct vector, checking its new length. -/
def append : {a b : Kind} → Element a b → Value a → Value b → Option (Value a)
  | _, _, .path, xs, x => Vector.appendOne xs x
  | _, _, .origin, xs, x => Vector.appendOne xs x
  | _, _, .service, xs, x => Vector.appendOne xs x

/-- Calls update only the indicated destinations. Capture all inputs
before applying any returned mutations. -/
def mutate (lib : Code.Calls) (imports : Imports) :
    {Γ : Scope} → {r : Option Kind} → Op Γ r → Env Γ → Option (Output Value r × Env Γ)
  | _, _, .unitValue, env => some ((), env)
  | _, _, .push elem dst term, env => do
    let x ← term.eval (meaning lib) env
    let out ← append elem (dst.get env) x
    return ((), dst.set out env)
  | _, _, .distribute x bins, env => do
    let out ← imports.distribute (← x.eval (meaning lib) env) (bins.get env)
    return ((), bins.set out env)
  | _, _, .storage own held, env => do
    let out ← imports.storage ⟨own.get env, held.get env⟩
    return ((), held.set out.held (own.set out.storage env))
  | _, _, .paths dst m, env => do
    let out ← imports.paths m (dst.get env)
    return ((), dst.set out env)
  | _, _, .sort dst, env => some ((), dst.set (order (dst.get env)) env)
  | _, _, .dedup dst, env => some ((), dst.set (dedup (dst.get env)) env)
  | _, _, .merge dst xs, env => do
    let out ← imports.merge (dst.get env) (← xs.eval (meaning lib) env)
    return ((), dst.set out env)

/-- Link immutable calls, collection reads and procedures. -/
abbrev runtime (lib : Code.Calls) (imports : Imports) : Runtime actions where
  toMeaning := meaning lib
  items := items
  payload := Empty.elim
  act := mutate lib imports

/-- Unit-returning statements. -/
abbrev Body := Stmt actions none

/-- A compiler procedure over origin rows. -/
abbrev Proc (Γ : Scope) := Prove.Source.Typed.Control.Routine actions Γ none

end Blood.Compiler.Signature.Sources.Program
