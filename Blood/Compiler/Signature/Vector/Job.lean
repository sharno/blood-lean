import Blood.Compiler.Signature.Vector.Prune

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- A job determines the type and initial value of the extra parameter.
Storage always uses ordinary subsumption. -/
inductive Job : Form → Type where
  /-- Normalize a path table in a supplied mode. -/
  | paths (mode : Mode) : Job .paths
  /-- Normalize storage, appending proper descendants to held. -/
  | storage (held : List ParamPath) : Job .storage

variable {f : Form}

/-- The relation used to decide whether an input survives. -/
def Job.mode : Job f → Mode
  | .paths m => m
  | .storage _ => .plain

/-- The concrete extra parameter after the abstract transfer history. -/
def Job.argument : {form : Form} → Job form → List ParamPath → Arg form
  | _, .paths m, _ => Code.throughFlag m
  | _, .storage held, moved => held ++ moved

/-- Only the storage variant needs additional space. -/
def Job.reserved : Job f → Nat
  | .paths _ => 0
  | .storage held => held.length

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}
variable (job : Job f) (moved : List ParamPath)

theorem flag_eq :
    (flag f).eval (meaning eq lib) (frame n r w stack ps (job.argument moved)) =
      some (Code.throughFlag job.mode) := by
  cases job <;> rfl

theorem run_covered (ok : Code.Comparisons lib) (active : Points kept stack paths)
    (front : kept <+: ps) (atR : ps[r]? = some p) :
    covered.eval (meaning eq lib) (frame n r w stack ps (job.argument moved)) =
      some (Compact.representative job.mode p paths).isSome := by
  cases active with
  | empty =>
    simp [covered, nonempty, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
      meaning, Code.unary, Code.binary, Code.literal, frame, state, Compact.representative]
  | @push stack paths i q _ hit =>
    obtain ⟨tail, e⟩ := front
    have found : ps[i]? = some q := e ▸ read_front hit tail
    have first := top_eq (eq := eq) (lib := lib) (n := n) (r := r) (w := w)
      (stack := stack) (arg := job.argument moved) found
    have mode := flag_eq (eq := eq) (lib := lib) (n := n) (r := r) (w := w)
      (stack := stack ++ [i]) (ps := ps) job moved
    simp [covered, nonempty, item, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Code.read,
    resolve, Ref.get, meaning, Code.unary, Code.binary, Code.literal, frame, state, atR, Compact.representative]
    erw [first, mode]
    simp [ok.subsumes]

theorem representative_read {m : Mode} (active : Points kept stack paths)
    (front : kept <+: ps) (hit : Compact.representative m p paths = some q) :
    top.eval (meaning eq lib) (frame n r w stack ps arg) = some q := by
  cases active with
  | empty => contradiction
  | push _ readAt =>
    obtain ⟨tail, e⟩ := front
    simp [Compact.representative, Option.filter] at hit
    rw [← hit.2]
    exact top_eq (e ▸ read_front readAt tail)

end Blood.Compiler.Signature.Vector
