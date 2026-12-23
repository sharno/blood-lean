import Blood.Scalar.Source

/-! A total recognizer for the canonical scalar syntax printed by
Definition.render. The grammar requires parentheses on nested binary and
conditional expressions. No precedence guess is needed. The final exact
printing check covers the whole input, including names and whitespace. -/
namespace Blood.Scalar.Read

private abbrev Input := List Char

private abbrev Parser (α : Type) := Input → Option (α × Input)

private def operation : Parser Operator
  | '+' :: rest => some (.add, rest)
  | '-' :: rest => some (.sub, rest)
  | '*' :: rest => some (.mul, rest)
  | '/' :: rest => some (.div, rest)
  | '%' :: rest => some (.rem, rest)
  | '<' :: '<' :: rest => some (.shl, rest)
  | '>' :: '>' :: rest => some (.shr, rest)
  | '&' :: rest => some (.bitAnd, rest)
  | '|' :: rest => some (.bitOr, rest)
  | '^' :: rest => some (.bitXor, rest)
  | _ => none

private def literal {abi : ABI} : Parser (Expr abi) := fun chars => do
  let (digits, 'u' :: '6' :: '4' :: rest) := chars.span Char.isDigit | none
  guard (!digits.isEmpty)
  let n := digits.foldl (fun acc c => 10 * acc + (c.toNat - '0'.toNat)) 0
  if fits : n < 2^64 then some (.lit ⟨n, fits⟩, rest) else none

private def atom : (abi : ABI) → Parser (Expr abi) → Parser (Expr abi)
  | _, nested, '(' :: input => do
    let (e, ')' :: rest) ← nested input | none
    return (e, rest)
  | .unary, _, 'x' :: rest => some (.var .only, rest)
  | .binary, _, 'x' :: rest => some (.var .left, rest)
  | .binary, _, 'y' :: rest => some (.var .right, rest)
  | .slice, _, 'i' :: rest => some (.var .index, rest)
  | .slice, nested, 'x' :: 's' :: '[' :: input => do
    let (i, ']' :: rest) ← nested input | none
    return (.read i, rest)
  | _, _, input => literal input

private def layer (abi : ABI) (nested : Parser (Expr abi)) : Parser (Expr abi)
  | 'i' :: 'f' :: ' ' :: input => do
    let (a, ' ' :: '>' :: ' ' :: right) ← atom abi nested input | none
    let (b, ' ' :: '{' :: ' ' :: thenArm) ← atom abi nested right | none
    let (yes, ' ' :: '}' :: ' ' :: 'e' :: 'l' :: 's' :: 'e' :: ' ' :: '{' :: ' ' :: elseArm) ←
      nested thenArm | none
    let (no, ' ' :: '}' :: rest) ← nested elseArm | none
    return (.ifGt a b yes no, rest)
  | input => do
    let (a, suffix) ← atom abi nested input
    match suffix with
    | ' ' :: '}' :: _ => return (a, suffix)
    | ' ' :: binary =>
      let (op, ' ' :: right) ← operation binary | none
      let (b, rest) ← atom abi nested right
      return (.binary op a b, rest)
    | [] | _ :: _ => return (a, suffix)

private def expr (abi : ABI) : Nat → Parser (Expr abi)
  | 0 => fun _ => none
  | depth + 1 => layer abi (expr abi depth)

/-- Parse a closed expression under a fixed signature. -/
def expression (abi : ABI) (body : String) : Option (Expr abi) := do
  let (e, []) ← expr abi (body.length+1) body.toList | none
  return e

private def signature : String → Option ABI
  | "x: u64" => some .unary
  | "x: u64, y: u64" => some .binary
  | "xs: [u64], i: u64" => some .slice
  | _ => none

private def identifier (name : String) : Bool :=
  name.toList.head?.any Char.isLower && name.toList.all Char.isAlphanum && name != "main"

private def expect (input : Input) (text : String) : Option Input := do
  let token := text.toList
  guard (token.isPrefixOf input)
  return input.drop token.length

-- List operations and the explicit digit fold above reduce in the
-- kernel as well as in the driver that prepares a new batch.
private def candidate (mode : Mode) (line : String) : Option Definition := do
  let exportName ← expect line.toList "@export(\""
  let (alias, header) := exportName.span (· != '"')
  let name := String.ofList alias
  guard (identifier name)
  let args ← expect header ("\") pub fn " ++ name ++ "(")
  let (params, endArgs) := args.span (· != ')')
  let abi ← signature (String.ofList params)
  let raw ← expect endArgs ") -> u64 { "
  let (body, [' ', '}']) ← expr abi (raw.length+1) raw | none
  return ⟨name, abi, mode, body⟩

private def declarations : List String → Option (List Definition)
  | [] => some []
  | "@overflow(wrap)" :: line :: lines => do
    return (← candidate .wrap line) :: (← declarations lines)
  | line :: lines => do
    return (← candidate .checked line) :: (← declarations lines)

/-- The checked input file contains only the requested exports. -/
def render (ds : List Definition) : String :=
  "namespace probe;\n" ++ String.join (ds.map Definition.render)

/-- Reject unknown syntax, unsigned literal overflow, duplicate functions,
empty files and any unconsumed text. -/
def parse (text : String) : Option (List Definition) := do
  let "namespace probe;" :: lines := (text.toList.splitOn '\n').map String.ofList | none
  let defs ← declarations lines.dropLast
  guard (!defs.isEmpty && decide (defs.map Definition.name).Nodup && render defs == text)
  return defs

/-- An accepted file has exactly the displayed spelling of a nonempty,
unambiguously named list of well-scoped expressions. -/
theorem exact_input {text : String} {ds : List Definition} (ok : parse text = some ds) :
    render ds = text ∧ ds ≠ [] ∧ (ds.map Definition.name).Nodup := by
  unfold parse at ok
  split at ok <;> try contradiction
  obtain ⟨defs, _, accepted⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard] at accepted
  split at accepted <;> try contradiction
  rename_i facts
  cases accepted
  exact ⟨facts.2, facts.1⟩

end Blood.Scalar.Read
