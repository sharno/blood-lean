import Blood.Compiler.Infer.Resolve.Code

namespace Blood.Compiler.Infer.Program
open Prove.Source (Ref Environment resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Alternatives Exit thenDo unbind dropBindings inject)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- The two immutable inputs of a resolve call. -/
structure Request where
  /-- Body type table. -/
  nodes : List Ty
  /-- Original type ordinal. -/
  start : TypeId

/-- The current bound and type pointer can change independently. -/
abbrev Request.args (r : Request) (a : Arena) (cur : TypeId) (hops : Nat) :
    Environment Value walkArgs := (cur, hops, r.nodes.length, a, r.nodes, r.start, ())

/-- Installation of the root and its ordinal within the Infer arm. -/
abbrev Request.route (r : Request) (a : Arena) (cur : TypeId) (hops : Nat) (v root : Var)
    (i : Nat) : Environment Value routeArgs :=
  (root.index, root, v, i, r.args a cur hops)

/-- A break does not write the cursor. Only continue advances it. -/
def nextCursor (cur : TypeId) : Motion → TypeId
  | .done _ => cur
  | .follow ty => ty

/-- A link to another type remains inside the loop. -/
def motionExit : Motion → Exit TypeId
  | .done out => .yielded out
  | .follow _ => .skip

/-- Runtime parameterized by the checked variable lookup. -/
abbrev linkedRuntime (lookup : Lookup) := runtime (fun _ => none) lookup

/-- The slot and type vectors need not have equal lengths. This case
covers short catalogs, dangling variables and every slot constructor. -/
theorem route_exact (lib : Lookup) (fuel : Nat) (r : Request) (a : Arena)
    (cur : TypeId) (hops : Nat) (v root : Var) (i : Nat) :
    let motion := a.route cur root
    routeBody.run (linkedRuntime lib) fuel (r.route a cur hops v root i) =
      some (motionExit motion, r.route a (nextCursor cur motion) hops v root i) := by
  by_cases good : root.index < a.table.rows.slots.length
  · by_cases present : root.index < a.tys.length
    · cases h : a.table.rows.slots[root.index] <;>
        simp [routeBody, Request.route, Request.args, Stmt.run, Alternatives.run, thenDo,
          dropBindings, prepend, inject, Prove.Source.Typed.Term.eval, linkedRuntime, runtime,
          meaning, unary, binary, select, read, ref, resolve, Ref.get, Ref.set, good, present,
          Nat.not_le.mpr good, Nat.not_le.mpr present, h, Arena.route, nextCursor, motionExit]
    · simp [routeBody, Request.route, Request.args, Stmt.run, thenDo, inject,
        Prove.Source.Typed.Term.eval, linkedRuntime, runtime, meaning, unary, binary, read,
        resolve, Ref.get, good, present, Nat.not_le.mpr good, Nat.le_of_not_gt present,
        Arena.route, nextCursor, motionExit]
  · simp [routeBody, Request.route, Request.args, Stmt.run, thenDo, inject,
      Prove.Source.Typed.Term.eval, linkedRuntime, runtime, meaning, unary, binary, read,
      resolve, Ref.get, good, Nat.le_of_not_gt good, Arena.route, nextCursor, motionExit]

end Blood.Compiler.Infer.Program
