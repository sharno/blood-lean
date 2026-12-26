import Blood.Compiler.Infer.Unify.Vector.Code

namespace Blood.Compiler.Infer.Unify.Vector
open Unify.Source (Scope Kind)
open Occurs (State)
open Prove.Source.Typed.Control (Fallible Transfer Execution)

/-- The immutable vector arguments remain in scope across calls. -/
abbrev Env := Prove.Source.Environment Source.Value

/-- An iteration that finishes successfully falls through to the next. -/
def flag : Except UnifyErr Unit → Transfer UnifyErr Unit
  | .ok () => .value ()
  | .error e => .failed e

/-- Reconstruct all caller locals, on either path. -/
def encode {Γ : Scope} (frame : State → Memo → Env Γ) (out : Option Result) :
    Option (Transfer UnifyErr Unit × Env Γ) :=
  out.map fun result => (flag result.answer, frame result.state result.memo)

variable {Γ : Scope} {lib : Step.Library} {s : State} {m : Memo} {g : Goal}
  {rel : Types.Rel} {pairs : List Pair}

/-- The index is local to each iteration. Both updated receivers
escape on failure, while that index does not. -/
def atIndex (lib : Step.Library) (body : Step.Block (("i", .size) :: Γ) none)
    (i : Nat) (env : Env Γ) : Execution (Step.runtime lib) .error Γ none :=
  Fallible.pop (L := Source.language) (A := Step.actions) (M := Step.runtime lib)
    (err := Kind.error) (Γ := Γ) (k := none) [("i", .size)]
    (body.run (Step.runtime lib) 0 (i, env))

/-- Move a half-open source loop over two vectors to the ordered
comparison of their paired elements. A failing or absent result skips
every remaining pair, including failures after earlier writes. -/
theorem iterate (body : Step.Block (("i", .size) :: Γ) none)
    (frame : State → Memo → Env Γ)
    (step : ∀ {i p}, pairs[i]? = some p → ∀ s m,
      atIndex lib body i (frame s m) =
        encode frame (lib.compare .child s m (g.atPair p rel))) :
    Fallible.iterate (M := Step.runtime lib) (err := Kind.error) (Γ := Γ)
        (atIndex lib body) 0 pairs.length (frame s m) =
      encode frame (siblings (lib.compare .child) g rel pairs s m) := by
  suffices aux : ∀ (rest : List Pair) (i : Nat) (s : State) (m : Memo), pairs.drop i = rest →
      Fallible.iterate (M := Step.runtime lib) (err := Kind.error) (Γ := Γ)
        (atIndex lib body) i rest.length (frame s m) =
        encode frame (siblings (lib.compare .child) g rel rest s m) from
    aux pairs 0 s m List.drop_zero
  intro rest
  induction rest with
  | nil => intros; rfl
  | cons p ps ih =>
    intro i t next dropped
    have hit : pairs[i]? = some p := by rw [← List.head?_drop, dropped]; rfl
    have tail : pairs.drop (i + 1) = ps := by rw [← List.tail_drop, dropped]; rfl
    rw [List.length_cons, Fallible.iterate, step hit, siblings]
    cases lib.compare .child t next (g.atPair p rel) with
    | none => rfl
    | some out =>
      obtain ⟨answer, post, used⟩ := out
      cases answer with
      | error e => rfl
      | ok u => exact ih _ post used tail

end Blood.Compiler.Infer.Unify.Vector
