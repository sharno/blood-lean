import Blood.Prove.Numeric.Dispatch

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
  | .field recv method, .nil => do
    conversion method (← infer scope .value none recv)
  | .field recv method, .cons value .nil => do
    let lhs ← infer scope .value none recv
    let rhs ← infer scope .value (some lhs.type) value
    wrapping method lhs rhs
  | _, _ => none

private def record (infer : Infer) (scope : Context) : Expr → Fields → Option (Term scope)
  | .var "UnsignedSpan", .cons "lo" x (.cons "hi" y .nil) => do
    let lo ← check infer scope .value .uint x
    let hi ← check infer scope .value .uint y
    return binary lo hi .span (fun a b => some ⟨a, b⟩)
  | _, _ => none

private def cases (infer : Infer) (scope : Context) (pos : Position) (k : Kind) :
    Arms → Option (Table scope k)
  | .nil => some []
  | .cons key body tail => do
    let code ← check infer scope pos k body
    return (key, code) :: (← cases infer scope pos k tail)

private def letSome (infer : Infer) (scope : Context) (result : Kind) (name : String)
    (value fallback tail : Expr) : Option (Term scope) := do
  let ⟨.maybe k, optional⟩ ← infer scope .value none value | none
  let absent ← check infer scope .value result fallback
  let present ← check infer ((name, k) :: scope) .tail result tail
  return ⟨result, fun env => do
    match ← optional env with
    | some v => present (v, env)
    | none => absent env⟩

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
  | .var name => resolve name scope
  | .number text => number text expected
  | .field (.specialize "Option" type) "None" => do
    return literal (.maybe (← kind type)) none
  | .field (.field (.var "std") key) name => constant key name
  | .field (.var "CmpOp") name => cmpLiteral name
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
  | .call f args => call infer lib scope f args
  | .casesOf subject choices => do
    let scrutinee ← infer scope .value none subject
    let rows ← cases infer scope pos (← expected) choices
    dispatch scrutinee rows
  | .specialize .. | .index .. => none

/-- Depth bounds elaboration only. Running the resulting program does
not consume this fuel or impose a limit on argument values. -/
def infer (lib : Library) : Nat → Infer
  | 0 => fun _ _ _ _ => none
  | n+1 => step (infer lib n) lib

/-- Resolve the function and check the entire body at its result type. -/
def elaborate (lib : Library) (decl : Surface.Function) : Option Procedure := do
  let h ← header decl
  guard (!lib.any (·.header.name == h.name))
  let body ← check (infer lib 64) h.params .tail h.result decl.body
  return ⟨h, body⟩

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

end Blood.Prove.Numeric
