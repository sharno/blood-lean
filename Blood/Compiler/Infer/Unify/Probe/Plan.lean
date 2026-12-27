import Blood.Compiler.Infer.Unify.Probe.Vector

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)

/-- The comparison returns locally or makes exactly one call.
The vector helper checks arity itself. -/
inductive Job where
  /-- No child is reached. -/
  | answer (yes : Bool)
  /-- Ordinary element or SIMD lane. -/
  | child (p : Pair)
  /-- Tuple elements or type arguments. -/
  | vector (xs ys : List Nat)

/-- The eight explicit cases in the diagnostic are a smaller set
than those handled by the main structural comparison. -/
def choose (sigs : Signatures) : Ty → Ty → Job
  | .named p f xs, .named q g ys =>
    if sameNominal sigs ⟨p, f⟩ ⟨q, g⟩ then .vector xs ys else .answer false
  | .variant p f i, .variant q g j =>
    .answer (decide (i = j) && sameNominal sigs ⟨p, f⟩ ⟨q, g⟩)
  | .slice x, .slice y | .buf x, .buf y | .mut x, .mut y => .child ⟨⟨x⟩, ⟨y⟩⟩
  | .array l x, .array k y | .simd x l, .simd y k =>
    if l = k then .child ⟨⟨x⟩, ⟨y⟩⟩ else .answer false
  | .tuple xs, .tuple ys => .vector xs ys
  | .named .., _ | .variant .., _ | .slice _, _ | .buf _, _ | .mut _, _
  | .array .., _ | .simd .., _ | .tuple _, _ => .answer false
  | a@(.unit), b | a@(.never), b | a@(.bool), b | a@(.int ..), b
  | a@(.float _), b | a@(.text), b | a@(.param _), b | a@(.infer _), b
  | a@(.view _), b | a@(.fn ..), b | a@(.closure ..), b => .answer (decide (a = b))

/-- Head requirements and the ordered list of remaining checks. -/
def Job.pairs : Job → Option (List Pair)
  | .answer yes => if yes then some [] else none
  | .child p => some [p]
  | .vector xs ys => if xs.length = ys.length then some (Vector.items xs ys) else none

/-- The first failed structural test never changes the state, while
either recursive call can update the private memo. -/
def perform (lib : Library) (g : Goal) (n : Nat) (s : State) (m : Memo) : Job → Option Answer
  | .answer yes => some (yes, s, m)
  | .child p => lib.child s g.nodes g.sigs m p.left p.right n
  | .vector xs ys => lib.list s g.nodes g.sigs m xs ys n

set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- Equality with the diagnostic model for all heads and payloads,
even if a table entry or its signature is missing. -/
theorem pairs_eq (sigs : Signatures) (a b : Ty) :
    (choose sigs a b).pairs = Hint.inspect sigs a b := by
  cases a <;> cases b <;> first
    | rfl
    | simp [choose, Hint.inspect, decompose, Ty.layer, Types.Layer.label, Ty.children,
        Types.Layer.children, children, apply_ite Job.pairs, sameNominal_iff]
  all_goals simp [Job.pairs, Vector.items, sameNominal_iff]
  all_goals split <;> simp_all

end Blood.Compiler.Infer.Unify.Probe
