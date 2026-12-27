import Blood.Prove.Numeric.Layout

/-! Bidirectional elaboration for numeric functions. Expected types guide
unsuffixed literals. Every statement is translated before an application
receives any inputs, even on paths a given invocation will never take. -/
namespace Blood.Prove.Numeric
open Surface (Expr Args Arms Fields)

/-- An early return can only be interpreted as a branch at a function
tail, including a tail nested inside other tail-position branches. -/
inductive Position where
  /-- Ordinary value subexpression. -/
  | value
  /-- The continuation consists only of returning this value. -/
  | tail

/-- Recursive elaboration under a scope, optional type hint and position. -/
abbrev Infer := (Γ : Context) → Position → Option Kind → Expr → Option (Term Γ)

/-- A typed function environment, built in dependency order. -/
abbrev Library := List Procedure

variable {Γ : Context}

private def check (infer : Infer) (scope : Context) (pos : Position) (k : Kind)
    (e : Expr) : Option (Code scope k) := do
  let term ← infer scope pos (some k) e
  term.expect k

private def arguments (infer : Infer) (scope : Context) :
    (params : Context) → Args → Option (Frame scope → Option (Frame params))
  | [], .nil => some (fun _ => some ())
  | (_, k) :: more, .cons a rest => do
    let first ← check infer scope .value k a
    let tail ← arguments infer scope more rest
    return fun env => do return (← first env, ← tail env)
  | [], .cons .. | _ :: _, .nil => none

private def invoke (infer : Infer) (lib : Library) (scope : Context) (name : String)
    (args : Args) : Option (Term scope) := do
  let proc ← lib.find? (·.header.name == name)
  let actual ← arguments infer scope proc.header.params args
  return ⟨proc.header.result, fun env => (actual env).bind proc.body⟩

private def call (infer : Infer) (lib : Library) (scope : Context) :
    Expr → Args → Option (Term scope)
  | .var name, args => invoke infer lib scope name args
  | .field (.specialize "Option" type) "Some", .cons value .nil => do
    let k ← kind type
    let result ← check infer scope .value k value
    return unary result (.maybe k) fun v => some (some v)
  | .field (.field (.var "std") "u64") "mul_wide", .cons x (.cons y .nil) => do
    let a ← check infer scope .value .uint x
    let b ← check infer scope .value .uint y
    return binary a b .wide fun l r => some (mulWide l r)
  | .field recv method, .nil => do
    conversion method (← infer scope .value none recv)
  | .field (.field (.var "std") "u64") "to_i64", .cons value .nil => do
    let input ← check infer scope .value .uint value
    return unary input .sint fun v => some v.toInt64
  | .field recv method, .cons value .nil => do
    let lhs ← infer scope .value none recv
    let rhs ← infer scope .value (some lhs.type) value
    wrapping method lhs rhs
  | _, _ => none

private def payload (infer : Infer) (scope : Context) (expected : Option Kind)
    (name : String) (x : Expr) : Option (Term scope) := do
  match expected, name with
  | some (.maybe k), "Some" =>
    let v ← check infer scope .value k x
    return unary v (.maybe k) fun a => some (some a)
  | some .delta, "NonNeg" =>
    let v ← check infer scope .value .uint x
    return unary v .delta fun a => some (.nonNeg a)
  | some .delta, "Neg" =>
    let v ← check infer scope .value .uint x
    return unary v .delta fun a => some (.neg a)
  | some .mulSub, "InRange" =>
    let v ← check infer scope .value .uint x
    return unary v .mulSub fun a => some (.inRange a)
  | _, _ => none

private def record (infer : Infer) (scope : Context) : Expr → Fields → Option (Term scope)
  | .var "UnsignedSpan", .cons "lo" x (.cons "hi" y .nil) => do
    let lo ← check infer scope .value .uint x
    let hi ← check infer scope .value .uint y
    return binary lo hi .span (fun a b => some ⟨a, b⟩)
  | head, fields => do
    let ctor ← layout head
    let args ← initializers ctor.fields fields
    let code ← arguments infer scope ctor.fields args
    return ⟨ctor.result, fun env => (code env).map ctor.build⟩

private def cases (infer : Infer) (scope : Context) (pos : Position) (k : Kind) :
    Arms → Option (Table scope k)
  | .nil => some []
  | .forward => none
  | .cons key body tail => do
    let code ← check infer scope pos k body
    return (key, code) :: (← cases infer scope pos k tail)
  | .guarded .. => none

private def alternatives (infer : Infer) (scope : Context) (pos : Position) (k r : Kind) :
    Arms → Option (List (Alternative scope k r))
  | .nil => some []
  | .forward => none
  | .cons key body tail => do
    let p ← Pattern.read k key
    let code ← check infer (p.names ++ scope) pos r body
    return ⟨p, .always, code⟩ :: (← alternatives infer scope pos k r tail)
  | .guarded key condition body tail => do
    let p ← Pattern.read k key
    let test ← check infer (p.names ++ scope) .value .bool condition
    let code ← check infer (p.names ++ scope) pos r body
    return ⟨p, .whenTrue test, code⟩ :: (← alternatives infer scope pos k r tail)

private def letSome (infer : Infer) (scope : Context) (result : Kind) (name : String)
    (value fallback tail : Expr) : Option (Term scope) := do
  let ⟨.maybe k, optional⟩ ← infer scope .value none value | none
  let absent ← check infer scope .value result fallback
  let present ← check infer ((name, k) :: scope) .tail result tail
  return ⟨result, fun env => (optional env).bind fun arm =>
    arm.elim (absent env) (fun v => present (v, env))⟩

private def conditional (infer : Infer) (scope : Context) (pos : Position) (type : Option Kind)
    (condition yes no : Expr) : Option (Term scope) := do
  let test ← check infer scope .value .bool condition
  let left ← infer scope pos type yes
  let right ← check infer scope pos left.type no
  return branch test left.run right

private def letValue (infer : Infer) (scope : Context) (pos : Position) (expected : Option Kind)
    (name : String) (type : Option Surface.Ty) (value tail : Expr) : Option (Term scope) := do
  let init ← match type with
    | none => infer scope .value none value
    | some t => do
      let k ← kind t
      pure ⟨k, ← check infer scope .value k value⟩
  let rest ← infer ((name, init.type) :: scope) pos expected tail
  return ⟨rest.type, fun env => do rest.run (← init.run env, env)⟩

private def operands (expected : Option Kind) : Surface.Op → Option Kind
  | .or | .and => some .bool
  | .eq | .ne | .lt | .le | .gt | .ge => none
  | .bitOr | .bitAnd | .bitXor | .shl | .shr | .add | .sub | .mul | .div | .rem => expected

private def step (infer : Infer) (lib : Library) (scope : Context) (pos : Position)
    (expected : Option Kind) : Expr → Option (Term scope)
  | .var "true" => some (literal .bool true)
  | .var "false" => some (literal .bool false)
  | .var "I64_BIAS" => some (literal .uint signMask)
  | .var name => resolve name scope
  | .number text => number text expected
  | .field (.specialize "Option" type) "None" => do
    return literal (.maybe (← kind type)) none
  | .field (.field (.var "std") key) name => constant key name
  | .field (.var owner) name => do
    if let some v := variant owner name then return v
    field (← infer scope .value none (.var owner)) name
  | .field recv name => do field (← infer scope .value none recv) name
  | .unary op arg => do prefixOp op (← infer scope .value expected arg)
  | .binary op a b => do
    let lhs ← infer scope .value (operands expected op) a
    let rhs ← infer scope .value (some lhs.type) b
    operation op lhs rhs
  | .pair a b => do
    let left ← infer scope .value none a
    let right ← infer scope .value none b
    return binary left.run right.run (.pair left.type right.type) fun x y => some (x, y)
  | .record name fields => record infer scope name fields
  | .branch test a b => conditional infer scope pos expected test a b
  | .early test value rest => do
    let .tail := pos | none
    let result ← expected
    let test ← check infer scope .value .bool test
    let yes ← check infer scope .value result value
    let no ← check infer scope .tail result rest
    return branch test yes no
  | .unpack name value fallback tail => do
    let .tail := pos | none
    letSome infer scope (← expected) name value fallback tail
  | .bind name type value tail => letValue infer scope pos expected name type value tail
  | .implicitTag name => implicitValue expected name
  | .call (.implicitTag name) (.cons x .nil) => payload infer scope expected name x
  | .call f args => call infer lib scope f args
  | .casesOf subject choices => do
    let scrutinee ← infer scope .value none subject
    let result ← expected
    if (tags scrutinee.type).isSome then
      dispatch scrutinee (← cases infer scope pos result choices)
    else
      let rows ← alternatives infer scope pos scrutinee.type result choices
      Alternative.compile scrutinee.run rows
  | .isTag value pattern => do checkTag (← infer scope .value none value) pattern
  | .specialize .. | .index .. => none
  | .skip | .assign .. | .leave .. | .sequence .. | .destructure ..
  | .errdefer ..
  | .unpackBlock .. | .bindPair .. | .unpackPair .. | .update .. | .iterate .. | .recur .. | .handle ..
  | .vector .. | .comprehension .. | .rangeLoop .. | .rangeMap .. | .whileLoop .. | .next
  | .unitValue | .byMove .. | .forever .. | .loopElse .. | .breakWith .. | .lambda ..
  | .fails .. | .raise .. | .propagate ..
  | .orAssert .. | .orReturn .. | .orBreak .. | .requires ..
  | .store .. | .forEach .. | .discardOrBreak .. | .typeArgs .. | .byMut .. => none

/-- Depth bounds elaboration only. Running the resulting program does
not consume this fuel or impose a limit on argument values. -/
def infer (lib : Library) : Nat → Infer
  | 0 => fun _ _ _ _ => none
  | n+1 => step (infer lib n) lib

/-- Resolve the function and check the entire body at its result type. -/
def elaborateAt (fuel : Nat) (lib : Library) (decl : Surface.Function) : Option Procedure := do
  let h ← header decl
  guard (!lib.any (·.header.name == h.name))
  let body ← check (infer lib fuel) h.params .tail h.result decl.body
  return ⟨h, body⟩

/-- The standard expression depth limit of the numeric reader. -/
def elaborate := elaborateAt 64

/-- Parse and link a declaration, returning its independently typed code
only when the user-supplied signature agrees exactly. -/
def read (lib : Library) (h : Header) (text : String) : Option h.Body := do
  let proc ← elaborate lib (← Surface.parse text)
  if same : proc.header = h then return same ▸ proc.body
  else none

/-- Extend a library with a parsed declaration, allowing calls to
earlier definitions only. -/
def link (lib : Library) (text : String) : Option Library := do
  let proc ← elaborate lib (← Surface.parse text)
  return proc :: lib

/-- Read code against a proposed header or link it without a hint.
The latter has exactly the same denotation when the header agrees. -/
theorem link_eq {lib : Library} {h : Header} {text : String} {body : h.Body}
    (ok : read lib h text = some body) :
    link lib text = some (⟨h, body⟩ :: lib) := by
  obtain ⟨d, parsed, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨decl, code⟩, typed, same⟩ := Option.bind_eq_some_iff.mp rest
  simp only at same
  split at same <;> try contradiction
  rename_i eq
  subst decl
  cases same
  simp [link, parsed, typed]

/-- A closed group of definitions in dependency order. -/
def build (sources : List String) : Option Library := sources.foldlM link []

/-! Locality of name resolution. Each recursive call only needs the
callee lookups made by that subtree. The actual elaborator continues
to receive the whole library. -/
section Locality
variable {l r : Library} {f g : Infer}

/-- An agreement about direct calls, including failure of lookup. -/
def Agree (l r : Library) (names : List String) : Prop :=
  ∀ n ∈ names, l.find? (·.header.name == n) = r.find? (·.header.name == n)

theorem agree_append {xs ys : List String} :
    Agree l r (xs ++ ys) ↔ Agree l r xs ∧ Agree l r ys := by
  simp only [Agree, List.forall_mem_append]

theorem agree_cons {n : String} {xs : List String} :
    Agree l r (n :: xs) ↔
      l.find? (·.header.name == n) = r.find? (·.header.name == n) ∧ Agree l r xs := by
  simp only [Agree, List.forall_mem_cons]

private def Respects (l r : Library) (f g : Infer) : Prop :=
  ∀ e : Expr, Agree l r e.calls → ∀ env pos k, f env pos k e = g env pos k e

private theorem arguments_eq (rec : Respects l r f g) (env params : Context) (args : Args)
    (h : Agree l r args.calls) : arguments f env params args = arguments g env params args := by
  induction params generalizing args with
  | nil => cases args <;> rfl
  | cons decl more ih =>
    rcases decl with ⟨name, k⟩
    cases args with
    | nil => rfl
    | cons e tail =>
      rw [Args.calls, agree_append] at h
      simp only [arguments, check, rec e h.1, ih tail h.2]

private theorem cases_eq (rec : Respects l r f g) (env : Context) (pos : Position) (k : Kind)
    (arms : Arms) (h : Agree l r arms.calls) : cases f env pos k arms = cases g env pos k arms := by
  induction arms using cases.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 key body tail ih =>
    rw [Arms.calls, agree_append] at h
    simp only [cases, check, rec body h.1, ih h.2]
  | case4 => rfl

private theorem alternatives_eq (rec : Respects l r f g) (env : Context) (pos : Position)
    (k t : Kind) (arms : Arms) (h : Agree l r arms.calls) :
    alternatives f env pos k t arms = alternatives g env pos k t arms := by
  induction arms using alternatives.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 key body tail ih =>
    rw [Arms.calls, agree_append] at h
    simp only [alternatives, check, rec body h.1, ih h.2]
  | case4 key test body tail ih =>
    simp only [Arms.calls, agree_append] at h
    simp only [alternatives, check, rec test h.1.1, rec body h.1.2, ih h.2]

private theorem record_eq (rec : Respects l r f g) (env : Context) (head : Expr) (fields : Fields)
    (h : Agree l r (head.calls ++ fields.calls)) :
    record f env head fields = record g env head fields := by
  fun_cases record f env head fields with
  | case1 x y =>
    simp only [Fields.calls, agree_append] at h
    simp only [record, check, rec x h.2.1, rec y h.2.2.1]
  | case2 head fields _ =>
    simp only [record]
    cases layout head with
    | none => rfl
    | some desc =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases eq : initializers desc.fields fields with
      | none => rfl
      | some args =>
        have same := (agree_append.mp h).2
        rw [← initializer_calls eq] at same
        simp only [Option.bind_some, arguments_eq rec env desc.fields args same]

private theorem call_eq (rec : Respects l r f g) (env : Context) (head : Expr) (args : Args)
    (h : Agree l r (Expr.call head args).calls) :
    call f l env head args = call g r env head args := by
  fun_cases call f l env head args with
  | case1 name args =>
    simp only [Expr.calls, agree_cons] at h
    simp only [call, invoke, h.1, arguments_eq rec env _ args h.2]
  | case2 type value =>
    simp only [Expr.calls, Args.calls, agree_append] at h
    simp only [call, check, rec value h.2.1]
  | case3 x y =>
    simp only [Expr.calls, Args.calls, agree_append] at h
    simp only [call, check, rec x h.2.1, rec y h.2.2.1]
  | case4 recv method =>
    simp only [Expr.calls, agree_append] at h
    simp only [call, rec recv h.1]
  | case5 value =>
    simp only [Expr.calls, Args.calls, agree_append] at h
    simp only [call, check, rec value h.2.1]
  | case6 recv method value _ _ =>
    simp only [Expr.calls, Args.calls, agree_append] at h
    simp only [call, rec recv h.1, rec value h.2.1]
  | case7 => simp_all only [call]

private theorem step_eq (rec : Respects l r f g) : Respects l r (step f l) (step g r) := by
  intro e h env pos k
  fun_cases step f l env pos k e with
  | case1 | case2 | case3 | case4 | case5 | case6 | case7 | case8 | case17 | case19 | case21
  | case26 | case27 | case28 | case29 | case30 | case31 | case32 | case33 | case34 | case35
  | case36 | case37 | case38 | case39 | case40 | case41 | case42 | case43 | case44 | case45
  | case46 | case47 | case48 | case49 | case50 | case51 | case52 | case53 | case54 | case55
  | case56 | case57 | case58 | case59 | case60 | case61 | case62 | case63 | case64 =>
    simp_all only [step]
  | case9 pos owner name =>
    rw [Expr.calls] at h
    simp only [step, rec (.var owner) h]
  | case10 pos recv name =>
    rw [Expr.calls] at h
    simp only [step, rec recv h]
  | case11 pos op x =>
    rw [Expr.calls] at h
    simp only [step, rec x h]
  | case12 pos op a b | case13 pos a b =>
    rw [Expr.calls, agree_append] at h
    simp only [step, rec a h.1, rec b h.2]
  | case14 pos head fields =>
    rw [Expr.calls] at h
    exact record_eq rec env head fields h
  | case15 pos x y z =>
    simp only [Expr.calls, agree_append] at h
    simp only [step, conditional, check, rec x h.1.1, rec y h.1.2, rec z h.2]
  | case16 x y z =>
    simp only [Expr.calls, agree_append] at h
    simp only [step, check, rec x h.1.1, rec y h.1.2, rec z h.2]
  | case18 name x y z =>
    simp only [Expr.calls, agree_append] at h
    simp only [step, letSome, check, rec x h.1.1, rec y h.1.2, rec z h.2]
  | case20 pos name type x y =>
    rw [Expr.calls, agree_append] at h
    simp only [step, letValue, check, rec x h.1, rec y h.2]
  | case22 pos name x =>
    simp only [Expr.calls, Args.calls, agree_append] at h
    simp only [step, payload, check, rec x h.2.1]
  | case23 pos fn args _ =>
    simp only [step, call_eq rec env fn args h]
  | case24 pos subject choices =>
    rw [Expr.calls, agree_append] at h
    simp only [step, rec subject h.1, cases_eq rec env pos _ choices h.2,
      alternatives_eq rec env pos _ _ choices h.2]
  | case25 pos value pattern =>
    rw [Expr.calls] at h
    simp only [step, rec value h]

/-- Adding unrelated definitions cannot change an expression's typed
code, even if expressions in one of its nested branches are rejected. -/
theorem infer_eq (fuel : Nat) (e : Expr) (same : Agree l r e.calls)
    (env : Context) (pos : Position) (k : Option Kind) :
    infer l fuel env pos k e = infer r fuel env pos k e := by
  induction fuel generalizing e env pos k with
  | zero => rfl
  | succ n ih => exact step_eq ih e same env pos k

/-- Everything the linker needs to know about the surrounding library.
A failed lookup in a branch is significant even if that branch is never run. -/
def imports (lib : Library) (decl : Surface.Function) :=
  ((header decl).map fun h => lib.any (·.header.name == h.name),
   decl.body.calls.map fun name => lib.find? (·.header.name == name))

private theorem check_eq (n : Nat) {e : Expr} (same : Agree l r e.calls)
    (env : Context) (pos : Position) (k : Kind) :
    check (infer l n) env pos k e = check (infer r n) env pos k e := by
  unfold check
  rw [infer_eq n e same]

theorem elaborate_eq (fuel : Nat) {decl : Surface.Function} (same : imports l decl = imports r decl) :
    elaborateAt fuel l decl = elaborateAt fuel r decl := by
  unfold imports at same
  obtain ⟨fresh, calls⟩ := Prod.mk.inj same
  have agree : Agree l r decl.body.calls := List.map_inj_left.mp calls
  unfold elaborateAt
  cases h : header decl with
  | none => rfl
  | some hd =>
    rw [h, Option.map_some, Option.map_some] at fresh
    simp only [Option.bind_eq_bind, Option.bind_some, Option.some.inj fresh,
      check_eq fuel agree]

/-- Relinking preserves both success and failure on an optional parsed tree. -/
theorem compile_eq (fuel : Nat) {tree : Option Surface.Function}
    (same : tree.map (imports l) = tree.map (imports r)) :
    tree.bind (elaborateAt fuel l) = tree.bind (elaborateAt fuel r) := by
  cases tree with
  | none => rfl
  | some decl => exact elaborate_eq fuel (decl := decl) (Option.some.inj same)

/-- A verified definition can be reused after another prefix if exactly
the same helpers are available under its direct call names. -/
theorem relink {lib other : Library} {text : String} {p : Procedure}
    (ok : link lib text = some (p :: lib))
    {tree : Option Surface.Function} (parsed : Surface.parse text = tree)
    (same : tree.map (imports other) = tree.map (imports lib)) :
    link other text = some (p :: other) := by
  have shape (env : Library) :
      link env text = (tree.bind (elaborate env)).map (· :: env) := by
    unfold link
    rw [parsed]
    cases tree with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases elaborate env t <;> rfl
  rw [shape] at ok
  obtain ⟨q, eq, sameList⟩ := Option.map_eq_some_iff.mp ok
  cases sameList
  rw [shape, show tree.bind (elaborate other) = tree.bind (elaborate lib)
    from compile_eq 64 same, eq]
  rfl

end Locality
end Blood.Prove.Numeric
