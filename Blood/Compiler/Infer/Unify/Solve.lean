import Blood.Compiler.Infer.Unify.Diagnostic

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- One decision after resolving both type IDs. The order of the
Never and variable cases depends on the direction of comparison. -/
inductive Plan where
  /-- No more equations. -/
  | done
  /-- An absent node or an incompatible bottom type. -/
  | mismatch
  /-- Free variables on both sides. -/
  | union (x y : Var)
  /-- One free variable, and a target with any read views stripped. -/
  | bind (v : Var) (t : TypeId)
  /-- Continue past a read view on either side. -/
  | peel (pair : Pair)
  /-- Borrow an actual as a view of a precisely matching element. -/
  | borrow (element : TypeId)
  /-- Viewness is significant. Diagnose the failure. -/
  | hint
  /-- Both heads are concrete. -/
  | concrete (a b : Ty)

/-- Only a leading View affects this policy. -/
def view (t : Ty) : Option TypeId :=
  match t with
  | .view i => some ⟨i⟩
  | .unit | .never | .bool | .int .. | .float _ | .text | .named .. | .param _
  | .slice _ | .array .. | .tuple _ | .simd .. | .buf _ | .fn .. | .closure ..
  | .mut _ | .variant .. | .infer _ => none

/-- Two leading views descend together. Borrowing a plain supplied
value changes the comparison to Exact, preserving inner views. -/
def classify (g : Goal) (a b : Ty) : Plan :=
  if g.rel ≠ .exact ∧ b = .never then .done
  else if g.rel = .read ∧ a = .never then .done
  else if a = .never then .mismatch
  else match variableOf a, variableOf b with
    | some x, some y => .union x y
    | some x, none => .bind x (strip g.nodes g.right g.rel)
    | none, some y =>
      match g.rel, view a with
      | .read, some x => .borrow x
      | .read, none | .write, _ | .exact, _ => .bind y g.left
    | none, none =>
      match g.rel, view a, view b with
      | .read, some x, some y => .peel ⟨x, y⟩
      | .read, some x, none => .borrow x
      | .read, none, some child => .peel ⟨g.left, child⟩
      | .exact, some _, none | .exact, none, some _ | .write, some _, none
      | .write, none, some _ => .hint
      | _, none, none | .exact, some _, some _ | .write, some _, some _ => .concrete a b

/-- An identical pair never reads the body table, even for missing IDs. -/
def plan (g : Goal) : Plan :=
  if g.left = g.right then .done
  else match g.nodes[g.left.index]?, g.nodes[g.right.index]? with
    | some x, some y => classify g x y
    | none, _ | _, none => .mismatch

/-- Pass each successful child's state and cache to the next, in order.
A diagnostic or exhausted child skips the remaining pairs. -/
def siblings (go : Go) (g : Goal) (rel : Types.Rel) : List Pair → State → Memo → Option Result
  | [], s, m => some ⟨.ok (), s, m⟩
  | p :: ps, s, m => do
    let out ← go s m (g.atPair p rel)
    match out.answer with
    | .error _ => return out
    | .ok () => siblings go g rel ps out.state out.memo

/-- A View is the only constructor that propagates the current relation. -/
def childRel (rel : Types.Rel) (a : Ty) : Types.Rel :=
  if (view a).isSome then rel else .exact

/-- All structural requirements are checked before the first child call. -/
def compareChildren (go : Go) (g : Goal) (s : State) (m : Memo) (a b : Ty) : Option Result :=
  match decompose g.sigs a b with
  | none => some ⟨.error (.mismatch g.left g.right), s, m⟩
  | some xs => siblings go g (childRel g.rel a) xs s m

/-- A failed pair can never be used as a completed fact. -/
def Result.remember (p : Pair) (out : Result) : Result :=
  match out.answer with
  | .ok () => { out with memo := out.memo.remember p }
  | .error _ => out

/-- Memoization covers only the concrete branch. -/
def compareHeads (go : Go) (g : Goal) (s : State) (m : Memo) (a b : Ty) : Option Result :=
  match m.visit g.pair g.rel with
  | .hit => some ⟨.ok (), s, m⟩
  | .direct next => compareChildren go g s next a b
  | .record => (compareChildren go g s m a b).map (Result.remember g.pair)

/-- Execute the selected operation, preserving the caller's memo across
all nonrecursive imports. -/
def perform (go : Go) (g : Goal) (s : State) (m : Memo) : Plan → Option Result
  | .done => some ⟨.ok (), s, m⟩
  | .mismatch => some ⟨.error (.mismatch g.left g.right), s, m⟩
  | .union x y =>
    let (answer, a) := s.arena.unionVars x y
    some ⟨answer, ⟨a, s.scratch⟩, m⟩
  | .bind v t => (s.bindVar g.nodes v t).map fun x => ⟨x.1, x.2, m⟩
  | .peel p => go s m (g.atPair p .read)
  | .borrow x => go s m (g.atPair ⟨x, g.right⟩ .exact)
  | .hint => some ⟨.error (Hint.diagnose s.arena g), s, m⟩
  | .concrete a b => compareHeads go g s m a b

/-- The second resolve reads the state returned by the first one. -/
def resolvePair (s : State) (g : Goal) : Goal × State :=
  let (x, left) := s.resolve g.nodes g.left
  let (y, right) := left.resolve g.nodes g.right
  (g.atPair ⟨x, y⟩ g.rel, right)

/-- Depth bounds only recursion through infer_unify_go. Arbitrarily
many siblings at a given depth share the same remaining budget. -/
def solve : Nat → Go
  | 0 => fun _ _ _ => none
  | n+1 => fun s m g =>
    let (heads, next) := resolvePair s g
    perform (solve n) heads next m (plan heads)

end Blood.Compiler.Infer.Unify
