import Blood.Compiler.Signature.Sources.Program.Map
import Blood.Compiler.Signature.Sources.Program.Collect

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

variable {copied : Bool} {lib : Code.Calls} {imp : Imports} {xs ys : List Origin}

/-- The five input vectors are read in order. Assignment changes
only the srcs slot. -/
theorem run_emit (g : Groups) (cap : g.size + (if copied then 1 else 0) < 2^64) :
    emit.run (runtime lib imp) 0 ([], buffers copied g xs ys) =
      some (.normal, finish g copied, buffers copied g (finish g copied) ys) := by
  let env := buffers copied g xs ys
  let a := g.args.storage.map Origin.storage
  let b := a ++ g.args.held.map Origin.held
  let c := b ++ g.slots.map Origin.typeSlot
  let d := c ++ g.captures.map Origin.callableEnv
  unfold Groups.size at cap
  have take := map_paths (r := none) (lib := lib) (imp := imp) (Γ := groups)
  have own := take .storage env g.args.storage [] (by simp; omega)
  have held := take .held env g.args.held a (by simp [a]; omega)
  have slots := take .slot env g.slots b (by simp [b, a]; omega)
  have captures := take .capture env g.captures c (by simp [c, b, a]; omega)
  have services := map_services (lib := lib) (imp := imp) env g.services d
    (by simp [d, c, b, a]; omega)
  simp only [emit, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve,
    runtime, meaning, items, Option.bind_eq_bind, Option.bind_some]
  erw [own]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  erw [held]
  simp only [Option.bind_some]
  erw [slots]
  simp only [Option.bind_some]
  erw [captures]
  simp only [Option.bind_some]
  erw [services]
  have len : g.emit.length + (if copied then 1 else 0) < 2^64 := by
    rw [Groups.emit_length]
    exact cap
  cases copied
  · rfl
  · have extra : (d ++ g.services.map Origin.scopedService).length + 1 < 2^64 := len
    simp only [Option.bind_eq_bind, Option.bind_some, ref, resolve,
      mutate, append, Vector.appendOne, Prove.Source.Typed.Term.eval, meaning]
    erw [ite_eq_left_of_eq_true _ _ (eq_true extra)]
    rfl

/-- All four intermediate sums and the final allocation size agree
with the number of non-marker entries. The optional final push can grow the vector. -/
theorem run_capacity (g : Groups) (cap : g.size < 2^64) :
    capacity.eval (meaning lib) (buffers copied g xs ys) = some g.emit.length := by
  rw [Groups.emit_length]
  unfold Groups.size at *
  have two : g.args.storage.length + g.args.held.length < 2^64 := by omega
  have three : g.args.storage.length + g.args.held.length + g.slots.length < 2^64 := by omega
  have four : g.args.storage.length + g.args.held.length + g.slots.length +
      g.captures.length < 2^64 := by omega
  simp [capacity, Prove.Source.Typed.Term.eval, read, Ref.get, resolve, meaning,
    items, buffers, two, three, four, cap]

end Blood.Compiler.Signature.Sources.Program
