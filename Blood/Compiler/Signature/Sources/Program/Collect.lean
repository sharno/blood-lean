import Blood.Compiler.Signature.Sources.Program.Classify

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Routine Alternatives unbind forList resume thenDo)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {lib : Code.Calls} {imp : Imports} {xs ys : List Origin}

/-- The classifier's callers keep the two source rows alongside the
five accumulators in reverse binding order. -/
abbrev buffers (copied : Bool) (g : Groups) (xs ys : List Origin) : Env groups :=
  (copied, g.services, g.captures, g.slots, g.args.held, g.args.storage, xs, ys, ())

variable {copied : Bool}

/-- One step of either input pass. -/
def route (lib : Code.Calls) (imp : Imports) (o : Origin) (env : Env groups) :
    Outcome (Env groups) Unit :=
  unbind (distribute.run (runtime lib imp) 0 (o, env))

theorem route_one (linked : Linked imp) (o : Origin) (g : Groups)
    (cap : g.size + 1 < 2^64) :
    route lib imp o (buffers copied g xs ys) =
      some (.normal, buffers copied (g.add (Groups.one o)) xs ys) := by
  simp [route, distribute, Stmt.run, unbind, Prove.Source.Typed.Term.eval, read, ref,
    Ref.get, Ref.set, resolve, runtime, meaning, mutate, Bins.get, Bins.set, buffers,
    linked.distribute o g cap]

theorem route_all (linked : Linked imp) (os : List Origin) (g : Groups)
    (cap : g.size + os.length < 2^64) :
    forList (route lib imp) os (buffers copied g xs ys) =
      some (.normal, buffers copied (g.add (Groups.collect os)) xs ys) := by
  induction os generalizing g with
  | nil => simp [forList, Groups.collect]
  | cons x os ih =>
    rw [List.length_cons] at cap
    have fits : (g.add (Groups.one x)).size + os.length < 2^64 := by
      rw [Groups.size_add]
      have := Groups.size_one x
      omega
    rw [forList, route_one linked x g (by omega), Groups.collect, ← Groups.add_assoc]
    exact ih _ fits

/-- Neither pass alters the input of the other. -/
theorem run_collect (linked : Linked imp) (cap : xs.length + ys.length < 2^64) :
    collect.run (runtime lib imp) 0 (buffers copied Groups.empty xs ys) =
      reduce.run (runtime lib imp) 0 (buffers copied (Groups.collect (xs ++ ys)) xs ys) := by
  have one := route_all (copied := copied) (lib := lib) (xs := xs) (ys := ys) linked xs Groups.empty
    (by change 0 + xs.length < 2^64; omega)
  rw [Groups.empty_add] at one
  have two := route_all (copied := copied) (lib := lib) (xs := xs) (ys := ys) linked ys (Groups.collect xs)
    (by have := Groups.size_collect xs; omega)
  rw [Groups.collect_append]
  change thenDo (forList (route lib imp) xs (buffers copied Groups.empty xs ys))
    (fun s => thenDo (forList (route lib imp) s.2.2.2.2.2.2.2.1 s)
      (reduce.run (runtime lib imp) 0)) = _
  rw [one]
  change thenDo (forList (route lib imp) ys (buffers copied (Groups.collect xs) xs ys)) _ = _
  rw [two]
  rfl

end Blood.Compiler.Signature.Sources.Program
