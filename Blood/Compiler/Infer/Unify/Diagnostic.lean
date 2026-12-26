import Blood.Compiler.Infer.Unify.Heads

/-! The pinned view-mismatch diagnostic has its own bounded comparison.
The recursive unifier enters it inside a mark, so resolution cannot
compress links. This probe never binds variables. A failed child ends the
entire probe, making its private cache unobservable. -/
namespace Blood.Compiler.Infer.Unify.Hint

/-- The read-only probe uses raw equality for signatures, unlike the
unifier, which compares their parameter and return types recursively. -/
def inspect (sigs : Signatures) (a b : Ty) : Option (List Pair) :=
  match a with
  | .named .. | .variant .. | .slice _ | .buf _ | .mut _ | .array .. | .simd .. | .tuple _ =>
    decompose sigs a b
  | .fn .. | .closure .. | .view _ | .unit | .never | .bool | .int .. | .float _ | .text
  | .param _ | .infer _ => if a = b then some [] else none

/-- These two shapes are compatible without any new binding. -/
def wildcard (t : Ty) : Bool := decide (t = .never) || (variableOf t).isSome

/-- Resolve once before stripping all visible outer views. -/
def head (a : Arena) (nodes : List Ty) (t : TypeId) : TypeId :=
  strip nodes (a.resolve nodes t).1 .read

/-- The diagnostic uses a fresh set, populated even for a read, and
counts depth separately from the shared inline allowance. -/
def probe (a : Arena) : Nat → Memo → Goal → Option Memo
  | 0, _, _ => none
  | n+1, m, g => do
    let x := head a g.nodes g.left
    let y := head a g.nodes g.right
    if x = y then return m
    let left ← g.nodes[x.index]?
    let right ← g.nodes[y.index]?
    if wildcard left || wildcard right then return m
    let p := Pair.mk x y
    let descend := fun cache => do
      let pairs ← inspect g.sigs left right
      pairs.foldlM (fun next pair => probe a n next (g.atPair pair .read)) cache
    match m.visit p .exact with
    | .hit => return m
    | .direct next => descend next
    | .record => return (← descend m).remember p

/-- Both answers are rejections. The comparison controls the message only. -/
def diagnose (a : Arena) (g : Goal) : UnifyErr :=
  if (probe a g.nodes.length .fresh g).isSome then .viewMismatch g.left g.right
  else .mismatch g.left g.right

end Blood.Compiler.Infer.Unify.Hint
