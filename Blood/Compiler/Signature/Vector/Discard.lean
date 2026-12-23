import Blood.Compiler.Signature.Vector.Keep

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (unbind thenDo)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} {n r w fuel : Nat} {ps kept gap rest paths : List ParamPath}
    {p q : ParamPath} {stack : List Nat} {arg : Arg f}

theorem run_promote (pre rest held : List ParamPath) (p : ParamPath)
    (fit : held.length + 1 < 2^64) :
    promote.run (runtime eq lib sorter imports) fuel
      (frame (f := .storage) n pre.length w stack (pre ++ p :: rest) held) =
      some (.normal, frame (f := .storage) n pre.length w stack (pre ++ vacant :: rest)
        (held ++ [p])) := by
  simp [promote, Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, Ref.set, runtime, meaning, mutate, Supply.run, frame, state,
    extra, Option.map, Option.get, exchange_boundary, unbind, appendOne, fit]

/-- Ignoring a path and transferring it to held both advance r
without advancing w. The newly dead slot remains inside the gap. -/
theorem run_discard (ok : Code.Comparisons lib) (job : Job f) (moved : List ParamPath)
    (topAt : top.eval (meaning eq lib)
      (frame n (kept ++ gap).length kept.length stack ((kept ++ gap) ++ p :: rest)
        (job.argument moved)) = some q)
    (fits : job.reserved + moved.length + 1 < 2^64) :
    ∃ x, (discard f).run (runtime eq lib sorter imports) fuel
      (frame n (kept ++ gap).length kept.length stack ((kept ++ gap) ++ p :: rest)
        (job.argument moved)) =
      some (.skip, frame n (kept ++ gap).length kept.length stack
        ((kept ++ gap) ++ x :: rest) (job.argument (if p = q then moved else moved ++ [p]))) := by
  cases job with
  | paths m => exact ⟨p, rfl⟩
  | storage held =>
    have test :
        (Prove.Source.Typed.Term.eval (meaning eq lib) (Γ := current .storage)
          (.one .neg (.call .pathEq (.cons top (.cons item .nil))))
          (frame n (kept ++ gap).length kept.length stack ((kept ++ gap) ++ p :: rest)
            ((Job.storage held).argument moved))) = some (decide (p ≠ q)) := by
      simp only [Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
        Option.bind_eq_bind, Option.bind_some]
      erw [topAt]
      simp [item, Prove.Source.Typed.Term.eval, Code.read, resolve, Ref.get,
        meaning, Code.unary, Code.binary, frame, state, ok.pathEq]
      exact eq_comm
    rw [discard, Stmt.run, Stmt.run]
    erw [test]
    by_cases same : p = q
    · rw [ite_eq_left same, decide_eq_false (not_not_intro same)]
      exact ⟨p, rfl⟩
    · rw [ite_eq_right same, decide_eq_true same]
      have bound : (held ++ moved).length + 1 < 2^64 := by
        rw [List.length_append]
        exact fits
      refine ⟨vacant, ?_⟩
      erw [run_promote (eq := eq) (lib := lib) (sorter := sorter) (imports := imports)
        (fuel := fuel) (n := n) (w := kept.length) (stack := stack) _ rest _ p bound]
      simp [thenDo, Job.argument]
      rfl

end Blood.Compiler.Signature.Vector
