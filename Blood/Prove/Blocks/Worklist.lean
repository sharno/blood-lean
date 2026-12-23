import Blood.Prove.Blocks.Query
import Blood.Prove.Blocks.Reserve

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- Composition of the two scratch updates in the traversal. The
second guard checks the independent size of the output vector. -/
def Scratch.discover (s : Scratch) (v : Nat) (tag : UInt32) : Option Scratch := do
  let stamps ← s.stamps.set v tag
  guard (s.stack.length + 1 < 2^64)
  guard (s.nodes.length + 1 < 2^64)
  return ⟨stamps, s.stack ++ [v], s.nodes ++ [v]⟩

namespace Query

/-- The stop comparison is short-circuiting. If it succeeds no stamp
lookup or write is performed. -/
def visit (g : Query) (tag : UInt32) (s : Scratch) (v : Nat) : Option Scratch := do
  if g.stop = some v then return s
  let seen ← s.stamps.cells[v]?
  if seen = tag then return s
  s.discover v tag

/-- One range-loop iteration, including the predecessor buffer read. -/
def entry (g : Query) (tag : UInt32) (s : Scratch) (i : Nat) : Option Scratch := do
  g.visit tag s (← g.predAt i)

/-- The initial scan and every scan in the body use this same helper. -/
def scan (g : Query) (tag : UInt32) (v : Nat) (s : Scratch) : Option Scratch := do
  (← g.indices v).foldlM (g.entry tag) s

/-- Stack pop checks both the subtraction and index, then truncates
before scanning. Neighbors can push more pending vertices. -/
def pop (g : Query) (tag : UInt32) (s : Scratch) : Option Scratch := do
  guard (1 ≤ s.stack.length)
  let top := s.stack.length - 1
  let cur ← s.stack[top]?
  guard (top ≤ s.stack.length)
  g.scan tag cur { s with stack := s.stack.take top }

/-- Test at the top of the loop, including after the last pop. -/
def pending (s : Scratch) : Option Bool := some (decide (s.stack.length > 0))

/-- The mark, stack and output are carried across arbitrary finite
prefixes. A zero residual budget still allows the loop exit test. -/
def loop (g : Query) (tag : UInt32) (budget : Nat) (s : Scratch) : Option Scratch :=
  iterateWhile pending (g.pop tag) budget s

/-- Seed the work list unless the request is for a missing target. -/
def start (g : Query) (tag : UInt32) (budget : Nat) (table : Stamps) : Option Scratch := do
  let cleared := Scratch.mk table [] []
  if g.target ≥ g.count then return cleared
  g.loop tag budget (← g.scan tag g.target cleared)

/-- The only state carried over from a previous invocation is the
allocated stamp buffer and its exclusive upper epoch. -/
def run (g : Query) (ops : Ops) (budget : Nat) (s : Scratch) : Option (UInt32 × Scratch) := do
  let (tag, table) := ops.reserve s.stamps g.count
  return (tag, ← g.start tag budget table)

theorem pop_last (g : Query) (tag : UInt32) (st : Stamps) (pending : List Nat) (v : Nat)
    (out : List Nat) :
    g.pop tag ⟨st, pending ++ [v], out⟩ = g.scan tag v ⟨st, pending, out⟩ := by
  simp only [pop, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl pending.length), Nat.sub_self,
    List.getElem?_cons_zero, List.take_left, guard, Nat.le_add_left, Nat.le_add_right,
    ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
  rfl

end Query

end Blood.Prove.Blocks
