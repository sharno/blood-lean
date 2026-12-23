import Blood.Compiler.Infer.Resolve.Route

namespace Blood.Compiler.Infer.Program
open Prove.Source (Ref Environment resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Alternatives Exit thenDo unbind dropBindings inject)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- Contract for the two-pass lookup. Mutations are part of the answer. -/
def Implements (lib : Lookup) : Prop := ∀ t v, lib t v = some (t.find v)

variable {lib : Lookup}

theorem infer_exact (linked : Implements lib) (fuel : Nat) (r : Request) (a : Arena)
    (cur : TypeId) (hops : Nat) (v : Var) (i : Nat) :
    let (root, post) := a.lookup v
    let motion := post.route cur root
    inferBody.run (linkedRuntime lib) fuel (v, i, r.args a cur hops) =
      some (motionExit motion, v, i, r.args post (nextCursor cur motion) hops) := by
  unfold Implements at linked
  have route := route_exact lib fuel r (a.lookup v).2 cur hops v (a.lookup v).1 i
  simp only [Request.route, Request.args, Arena.lookup, linkedRuntime, runtime, meaning] at route
  simp [inferBody, Stmt.run, unbind, Prove.Source.Typed.Term.eval, act, linkedRuntime, runtime,
    meaning, unary, read, ref, resolve, Ref.get, Ref.set, Request.args, linked, Arena.lookup, route]

/-- A bound check or exhausted counter breaks before the type-node read. -/
theorem walk_stop (lib : Lookup) (fuel : Nat) (r : Request) (a : Arena)
    (cur : TypeId) (hops : Nat) (stop : cur.index ≥ r.nodes.length ∨ hops = 0) :
    walkBody.run (linkedRuntime lib) fuel (r.args a cur hops) =
      some (.yielded cur, r.args a cur hops) := by
  by_cases out : cur.index ≥ r.nodes.length
  · simp [walkBody, Request.args, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
      linkedRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, out]
  · simp [walkBody, Request.args, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
      linkedRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, out,
      stop.resolve_left out]

theorem walk_step (linked : Implements lib) (fuel : Nat) (r : Request) (a : Arena)
    (cur : TypeId) (n : Nat) {node : Ty} (hit : r.nodes[cur.index]? = some node) :
    let (motion, post) := a.next cur node
    walkBody.run (linkedRuntime lib) fuel (r.args a cur (n+1)) =
      some (motionExit motion, r.args post (nextCursor cur motion) n) := by
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp hit
  cases h : variableOf node with
  | none =>
    simp [walkBody, Request.args, Stmt.run, Alternatives.run, thenDo, unbind, dropBindings,
      prepend, inject, Prove.Source.Typed.Term.eval, linkedRuntime, runtime, meaning, unary, binary,
      select, read, ref, resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, eq, h,
      Arena.next, motionExit, nextCursor]
  | some v =>
    have inner := infer_exact linked fuel r a cur n v cur.index
    simp only [Request.args, linkedRuntime, runtime, meaning] at inner
    simp [walkBody, Request.args, Stmt.run, Alternatives.run, thenDo, unbind, dropBindings,
      prepend, Prove.Source.Typed.Term.eval, linkedRuntime, runtime, meaning, unary, binary, select,
      read, ref, resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, eq, h, Arena.next, inner]

end Blood.Compiler.Infer.Program
