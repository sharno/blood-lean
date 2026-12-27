import Blood.Prove.Numeric.Control.Choice

namespace Blood.Prove.Numeric.Control
open Blood.Surface (Expr Arms Args)

/-- A recursive step under a lexical scope and an expected normal exit. -/
abbrev Build (r : Kind) := (Γ : Context) → (k : Option Kind) → Expr → Option (Action Γ r k)

variable {r : Kind}

private def expect (read : Infer) (Γ : Context) (k : Kind) (e : Expr) :
    Option (Code Γ k) := do
  let v ← read Γ .value (some k) e
  v.expect k

-- Unqualified option constructors need the expected payload type.
private def pureValue (read : Infer) (Γ : Context) :
    (k : Kind) → Expr → Option (Code Γ k)
  | .maybe _, .field (.var "Option") "None" => some fun _ => some none
  | .maybe t, .call (.field (.var "Option") "Some") (.cons e .nil) => do
    let v ← expect read Γ t e
    return fun frame => (v frame).map some
  | k, e => expect read Γ k e

private def result (read : Infer) (Γ : Context) (k : Option Kind) (e : Expr) :
    Option (Action Γ r k) :=
  match k with
  | none => none
  | some t => do return value (← pureValue read Γ t e)

private def rows (build : Build r) (Γ : Context) (k : Option Kind) (t : Kind) :
    Arms → Option (List (Row Γ r k t))
  | .nil => some []
  | .forward => none
  | .cons key body tail => do
    let pat ← Pattern.read t key
    let code ← build (pat.names ++ Γ) k body
    return ⟨pat, code⟩ :: (← rows build Γ k t tail)
  | .guarded .. => none

private def guarded : Arms → Bool
  | .nil | .forward => false
  | .cons _ _ tail => guarded tail
  | .guarded .. => true

private def dispatch (build : Build r) (read : Infer) (Γ : Context) (k : Option Kind)
    (subject : Expr) (arms : Arms) : Option (Action Γ r k) := do
  let term ← read Γ .value none subject
  -- Finite enum tables and guarded arms have an existing expression
  -- semantics. It rejects effects anywhere inside those alternatives.
  if (tags term.type).isSome || guarded arms then
    return ← result read Γ k (.casesOf subject arms)
  let arms ← rows build Γ k term.type arms
  guard (Row.allCases arms)
  return Row.dispatch term.run arms

-- The first arm can supply the type of an unannotated initializer.
-- All other arms are checked independently at that same type.
private def hint (read : Infer) (Γ : Context) : Expr → Option Kind
  | .casesOf subject (.cons key body _) => do
    let term ← read Γ .value none subject
    let pat ← Pattern.read term.type key
    return (← read (pat.names ++ Γ) .value none body).type
  | expr => (read Γ .value none expr).map Term.type

private def initLocal (build : Build r) (read : Infer) (Γ : Context) (k : Option Kind)
    (name : String) (annotation : Option Surface.Ty) (e tail : Expr) :
    Option (Action Γ r k) := do
  let t ← match annotation with
    | none => hint read Γ e
    | some ty => kind ty
  let init ← build Γ (some t) e
  let body ← build ((name, t) :: Γ) k tail
  return localValue name init body

private def matchOrReturn (build : Build r) (read : Infer) (Γ : Context) (k : Option Kind)
    (key e fallback tail : Expr) : Option (Action Γ r k) := do
  let term ← read Γ .value none e
  let pat ← Pattern.read term.type key
  let matched ← build (pat.names ++ Γ) k tail
  let failed ← build Γ (some r) fallback
  return select term.run pat matched (leave failed)

private def tests (read : Infer) (Γ : Context) : Expr → Option (Test Γ)
  | .binary .and left right => do
    let a ← tests read Γ left
    let b ← tests read (a.names ++ Γ) right
    return a.both b
  | .isTag subject key => do
    let term ← read Γ .value none subject
    return Test.matchesValue term.run (← Pattern.read term.type key)
  | test => do
    let pred ← expect read Γ .bool test
    return ⟨[], fun frame => (pred frame).map (fun ok => if ok then some () else none)⟩

private def introduces : Expr → Bool
  | .isTag .. => true
  | .binary .and a b => introduces a || introduces b
  | _ => false

private def conditional (build : Build r) (read : Infer) (Γ : Context) (k : Option Kind)
    (test yes no : Expr) : Option (Action Γ r k) := do
  let alt ← build Γ k no
  if introduces test then
    let cond ← tests read Γ test
    let body ← build (cond.names ++ Γ) k yes
    return cond.branchOn body alt
  return choose (← expect read Γ .bool test) (← build Γ k yes) alt

private def step (build : Build r) (read : Infer) (Γ : Context) (k : Option Kind) :
    Expr → Option (Action Γ r k)
  | .skip | .unitValue => match k with
    | none => some (fun env next => next env ())
    | some _ => none
  | .assign name rhs => match k with
    | none => do
      let slot ← Cell.find name Γ
      return store slot (← pureValue read Γ slot.type rhs)
    | some _ => none
  | .sequence first tail => do return thenDo (← build Γ none first) (← build Γ k tail)
  | .leave expr => do return leave (← build Γ (some r) expr)
  | .branch test yes no => conditional build read Γ k test yes no
  | .early test yes no => conditional build read Γ k test (.leave yes) no
  | .casesOf subject arms => dispatch build read Γ k subject arms
  | .bind name type expr tail => initLocal build read Γ k name type expr tail
  | .unpack name e fallback tail =>
    matchOrReturn build read Γ k (.call (.implicitTag "Some") (.cons (.var name) .nil))
      e fallback tail
  | .destructure key e fallback tail => matchOrReturn build read Γ k key e fallback tail
  | expr => result read Γ k expr

/-- Structural fuel is spent during elaboration only. The resulting
code contains no instruction limit or fallback for exhausted fuel. -/
def compile (read : Infer) (r : Kind) : Nat → Build r
  | 0 => fun _ _ _ => none
  | n+1 => step (compile read r n) read

/-- Compile an entire block, with an implicit return on normal exit. -/
def block (lib : Library) (h : Header) (e : Expr) : Option h.Body := do
  let body ← compile (infer lib 64) h.result 64 h.params (some h.result) e
  return run body

end Blood.Prove.Numeric.Control
