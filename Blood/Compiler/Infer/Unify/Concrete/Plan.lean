import Blood.Compiler.Infer.Unify.Vector.Pairs

namespace Blood.Compiler.Infer.Unify.Concrete
open Unify.Vector (Params)
open Types (Rel)

/-- The concrete comparison has five possible continuations. The two
bulk calls carry evidence for every right-hand access in their loops. -/
inductive Job where
  /-- Stop before any recursive call. -/
  | reject
  /-- Equal, with no children. -/
  | accept
  /-- One recursive call under the indicated policy. -/
  | child (p : Pair) (rel : Rel)
  /-- Compare two type argument vectors, always exactly. -/
  | vector (xs ys : List Nat) (aligned : xs.length = ys.length)
  /-- Compare parameters and, only on success, return types. -/
  | signature (ps qs : Params) (modes : ps.map Prod.fst = qs.map Prod.fst) (ret : Pair)

/-- Matching modes in order also establishes the arity check. -/
theorem arity {ps qs : Params} (modes : ps.map Prod.fst = qs.map Prod.fst) :
    ps.length = qs.length := by simpa using congrArg List.length modes

/-- Decide which call the arms of infer_unify_concrete request.
Only a shared reference keeps the relation of the outer comparison. -/
def choose (sigs : Signatures) (rel : Rel) : Ty → Ty → Job
  | .named p f xs, .named q g ys =>
    if h : xs.length = ys.length then
      if sameNominal sigs ⟨p, f⟩ ⟨q, g⟩ then .vector xs ys h else .reject
    else .reject
  | .variant p f i, .variant q g j =>
    if decide (i = j) && sameNominal sigs ⟨p, f⟩ ⟨q, g⟩ then .accept else .reject
  | .slice x, .slice y | .buf x, .buf y | .mut x, .mut y => .child ⟨⟨x⟩, ⟨y⟩⟩ .exact
  | .view x, .view y => .child ⟨⟨x⟩, ⟨y⟩⟩ rel
  | .array l x, .array n y | .simd x l, .simd y n =>
    if l = n then .child ⟨⟨x⟩, ⟨y⟩⟩ .exact else .reject
  | .tuple xs, .tuple ys =>
    if h : xs.length = ys.length then .vector xs ys h else .reject
  | .fn ps x, .fn qs y =>
    if h : ps.map Prod.fst = qs.map Prod.fst then .signature ps qs h ⟨⟨x⟩, ⟨y⟩⟩ else .reject
  | .closure ps x f, .closure qs y g =>
    if f = g then
      if h : ps.map Prod.fst = qs.map Prod.fst then .signature ps qs h ⟨⟨x⟩, ⟨y⟩⟩ else .reject
    else .reject
  | .named .., _ | .variant .., _ | .slice _, _ | .buf _, _ | .view _, _
  | .mut _, _ | .array .., _ | .simd .., _ | .tuple _, _ | .fn .., _ | .closure .., _ => .reject
  | a@(.unit), b | a@(.never), b | a@(.bool), b | a@(.int ..), b
  | a@(.float _), b | a@(.text), b | a@(.param _), b | a@(.infer _), b =>
    if a = b then .accept else .reject

/-- Extract the requested equations independently of calling convention. -/
def Job.equations : Job → Option (Rel × List Pair)
  | .reject => none
  | .accept => some (.exact, [])
  | .child p rel => some (rel, [p])
  | .vector xs ys _ => some (.exact, Vector.items xs ys)
  | .signature ps qs _ ret => some (.exact, Vector.parameters ps qs ++ [ret])

end Blood.Compiler.Infer.Unify.Concrete
