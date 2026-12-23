import Blood.Compiler.Infer.Bind.Source.Code
import Blood.Compiler.Infer.Bind.Solved
import Blood.Compiler.Infer.Occurs.Source.Execute
import Blood.Compiler.Infer.Union.Execute

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- The solver needs only the previously established contracts. -/
structure Implements (lib : Library) : Prop where
  /-- The projection through the mutable table is exact. -/
  find : ∀ t v, lib.find t v = some (t.find v)
  /-- The sum bounding the resolver loop fits in a machine word. -/
  resolve : ∀ a nodes id, nodes.length + a.table.rows.slots.length < 2^64 →
    lib.resolve a nodes id = some (a.resolve nodes id)
  /-- The merge branch can redirect and bump rank in a single call. -/
  union : ∀ {a : Arena} {x y : Var}, Rule.Space a →
    Rule.Safe ((a.lookup x).2.lookup y).2 (a.lookup x).1 ((a.lookup x).2.lookup y).1 →
    lib.union a x y = some (a.unionVars x y)
  /-- The call includes all effects of the search. -/
  occurs : ∀ {nodes : List Ty} {s : State} {v : Var}, Ready nodes s.arena →
    Occurs.Source.Room nodes s.arena → s.scratch.Valid →
    v.index < s.arena.table.rows.slots.length → ∀ t, lib.occurs s nodes v t = s.occurs nodes v t
  /-- Updating an existing slot may cost one undo record. -/
  setSlot : ∀ {t : Table} {i : Nat} {old : Cell}, t.rows.read i = some old →
    ∀ s, (t.marks ≠ [] → t.undo.length + 1 < 2^64) → lib.setSlot t i s = t.setSlot i s

/-- State-independent values of the four local bindings and arguments. -/
structure Frame where
  /-- Body table. -/
  nodes : List Ty
  /-- Original variable. -/
  var : Var
  /-- Original type. -/
  ty : TypeId
  /-- Selected class. -/
  root : Var
  /-- Resolved target. -/
  target : TypeId

/-- Scope of the dispatch after both physical offsets are computed. -/
def Frame.env (f : Frame) (s : State) : Environment Value locals :=
  (f.target.index, f.root.index, f.target, f.root, s, f.nodes, f.var, f.ty, ())

/-- Normal operation preconditions for calls reached by the solver. -/
structure Valid (nodes : List Ty) (s : State) : Prop where
  /-- Valid variable references and bindings. -/
  ready : Ready nodes s.arena
  /-- Valid rank bytes. -/
  ranked : Ranked s.arena
  /-- Valid stamps. -/
  stamps : s.scratch.Valid
  /-- Enough room for resolution and the work queue. -/
  room : Occurs.Source.Room nodes s.arena
  /-- Enough room for both logged writes in the union branch. -/
  space : Rule.Space s.arena

theorem Valid.after {nodes : List Ty} {s p : State} (ok : Valid nodes s)
    (same : Equivalent s.arena p.arena) (stamps : p.scratch.Valid) : Valid nodes p :=
  ⟨ok.ready.equivalent same, ok.ranked.equivalent ok.ready.forest same, stamps, ok.room.after same,
    Rule.space_after ok.space same.toPreserved⟩

/-- Either return out of the dispatch or fall through to the function end. -/
def Ran (lib : Library) (f : Frame) (s : State) (code : Block locals none) (out : Response) : Prop :=
  ∃ flag, code.run (runtime lib) 0 (f.env s) = some (flag, f.env out.2) ∧ Rule.close flag = out.1

end Blood.Compiler.Infer.Solver
