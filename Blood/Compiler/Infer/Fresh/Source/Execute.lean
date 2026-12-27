import Blood.Compiler.Infer.Fresh.Source.Code
import Blood.Compiler.Infer.Fresh.Correct

namespace Blood.Compiler.Infer.Fresh.Source
open Prove.Source (Environment)
open Occurs (State)
open Prove.Source.Typed.Control (Fallible Transfer)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {ι : Type} {s : State} {nodes : List Ty} {ix : ι} {o : Origin} {k : Constraint}
  {originSite : Origin → Option Nat} {lib : Interner ι}

/-- Parameter order shared by the reader and interpreter. -/
def env (s : State) (ns : List Ty) (ix : ι) (o : Origin) (k : Constraint) :
    Environment (Value ι) args := (s, ns, ix, o, k, ())

/-- The four independent mutable operations implement the publication
step, including the exact site stored in the unbound slot. -/
theorem pushes_exact (originSite : Origin → Option Nat) (lib : Interner ι)
    (s : State) (ns : List Ty) (ix : ι) (o : Origin) (k : Constraint) (v : Var) (t : TypeId) :
    pushes.run (runtime originSite lib) 0 (t, o.site, v, env s ns ix o k) =
      some (.value (v, t), t, o.site, v, env ⟨publish s.arena o k t, s.scratch⟩ ns ix o k) := rfl

/-- The error branch deliberately keeps the updated type table and
index returned by the import, while preserving all inference columns. -/
def finish (s : State) (o : Origin) (k : Constraint) (v : Var) :
    Except Unsupported TypeId → Except Unsupported (Var × TypeId) × State
  | .error e => (.error e, s)
  | .ok t => (.ok (v, t), ⟨publish s.arena o k t, s.scratch⟩)

private theorem effect_exact (s : State) (ix : ι) (nodes : List Ty)
    (lib : Interner ι) (originSite : Origin → Option Nat) (o : Origin) (k : Constraint) :
    (runtime originSite lib).act (Γ := request)
      (.intern ((Prove.Source.resolve "types" Kind.types request).get (by decide))
        ((Prove.Source.resolve "ix" Kind.index request).get (by decide))
        (.call .infer (.cons (read "var") .nil)))
      (o.site, variableId s.arena, env s nodes ix o k) =
      (do
        let (a, ts, next) ← lib nodes ix (node s.arena)
        return (a, o.site, variableId s.arena, env s ts next o k)) := rfl

private def flag : Except Unsupported TypeId → Transfer Unsupported TypeId
  | .error e => .failed e
  | .ok t => .value t

private theorem intern_exact {answer : Except Unsupported TypeId}
    {ns : List Ty} {jx : ι} (called : lib nodes ix (node s.arena) = some (answer, ns, jx))
    (originSite : Origin → Option Nat) (o : Origin) (k : Constraint) :
    intern.run (runtime originSite lib) 0
      (o.site, variableId s.arena, env s nodes ix o k) =
      some (flag answer,
        o.site, variableId s.arena, env s ns jx o k) := by
  cases answer <;> rw [intern, Fallible.run, effect_exact, called] <;> rfl

private theorem read_var (s : State) (originSite : Origin → Option Nat) (nodes : List Ty)
    (ix : ι) (o : Origin) (k : Constraint) (fits : (variableId s.arena).index < 2^32) :
    ((.one .ofSize (.one .slots (read "inf")) : Term args .var)).eval
      (meaning ι originSite) (env s nodes ix o k) = some (variableId s.arena) := by
  exact Eq.trans (b := ordinal (variableId s.arena).index) rfl (ite_eq_left fits)

/-- Reduce the allocator to its sole fallible call. No law about
interning or its mutation behavior is required here. -/
theorem run_exact (fits : (variableId s.arena).index < 2^32)
    (atSite : originSite o = some o.site) {answer : Except Unsupported TypeId}
    {ns : List Ty} {jx : ι} (called : lib nodes ix (node s.arena) = some (answer, ns, jx)) :
    code.execValue (runtime originSite lib) 0 (env s nodes ix o k) =
      some ((finish s o k (variableId s.arena) answer).1,
        env (finish s o k (variableId s.arena) answer).2 ns jx o k) := by
  have invoke := intern_exact called originSite o k
  have first := read_var s originSite nodes ix o k fits
  have location : ((.one .site (read "origin") : Term (("var", Kind.var) :: args) .site)).eval
      (meaning ι originSite) (variableId s.arena, env s nodes ix o k) = some o.site := by
    exact atSite
  rw [Fallible.execValue, code, Fallible.run]
  have readVar : (Fallible.value (A := actions) (err := Kind.error)
      ((.one .ofSize (.one .slots (read "inf")) : Term args .var))).run
      (runtime originSite lib) 0 (env s nodes ix o k) =
      some (.value (variableId s.arena), env s nodes ix o k) := by
    rw [Fallible.run, first]
    rfl
  have readAt : (Fallible.value (A := actions) (err := Kind.error)
      ((.one .site (read "origin") : Term (("var", Kind.var) :: args) .site))).run
      (runtime originSite lib) 0 (variableId s.arena, env s nodes ix o k) =
      some (.value o.site, variableId s.arena, env s nodes ix o k) := by
    rw [Fallible.run, location]
    rfl
  rw [readVar]
  simp only [Fallible.proceed, Option.bind_eq_bind, Option.bind_some]
  rw [Fallible.run, readAt]
  simp only [Fallible.proceed, Option.bind_eq_bind, Option.bind_some]
  rw [Fallible.run, invoke]
  cases answer <;> rfl

end Blood.Compiler.Infer.Fresh.Source
