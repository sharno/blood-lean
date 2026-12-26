import Blood.Surface.Syntax

namespace Blood.Surface

/-- Tokens for arithmetic declarations. Unknown punctuation and strings
are outside the supported language and stop lexical analysis. -/
inductive Token where
  /-- An ASCII identifier or keyword. -/
  | word (spelling : String)
  /-- A decimal token with any suffix still attached. -/
  | number (spelling : String)
  /-- Arithmetic, Boolean, bitwise, or comparison operator. -/
  | op (operation : Op)
  /-- Delimiter, assignment, unary operator or separator. -/
  | punct (symbol : Char)
  /-- Function result arrow. -/
  | arrow
  /-- Arm separator. -/
  | arm
  /-- Fallback on an absent option. -/
  | coalesce
  /-- Compound assignment, kept distinct from an infix expression. -/
  | update (operation : Op)
  /-- A delimiter on a new line cannot continue the previous call,
  index or record construction. A touching prefix minus also starts a term. -/
  | boundary
deriving DecidableEq, Repr

private def restOfWord (c : Char) : Bool := c.isAlphanum || c == '_'

private def single : Char → Option Token
  | '+' => some (.op .add)
  | '-' => some (.op .sub)
  | '*' => some (.op .mul)
  | '/' => some (.op .div)
  | '%' => some (.op .rem)
  | '<' => some (.op .lt)
  | '>' => some (.op .gt)
  | '^' => some (.op .bitXor)
  | '|' => some (.op .bitOr)
  | '&' => some (.op .bitAnd)
  | c => if "()[]{},.:;=!~@?".toList.contains c then some (.punct c) else none

private def double : Char → Char → Option Token
  | '-', '>' => some .arrow
  | '=', '>' => some .arm
  | '?', '?' => some .coalesce
  | '+', '=' => some (.update .add)
  | '-', '=' => some (.update .sub)
  | '=', '=' => some (.op .eq)
  | '!', '=' => some (.op .ne)
  | '<', '=' => some (.op .le)
  | '>', '=' => some (.op .ge)
  | '<', '<' => some (.op .shl)
  | '>', '>' => some (.op .shr)
  | '|', '|' => some (.op .or)
  | '&', '&' => some (.op .and)
  | _, _ => none

/-- Read a single token and its unconsumed suffix. -/
def next (first : Char) (xs : List Char) : Option (Token × List Char) := do
  if restOfWord first then
    let (word, rest) := xs.span restOfWord
    let spelling := String.ofList (first :: word)
    return (if first.isDigit then .number spelling else .word spelling, rest)
  if let second :: rest := xs then
    if let some pair := double first second then return (pair, rest)
  return (← single first, xs)

private def startsTerm (token : Token) (rest : List Char) : Bool :=
  match token with
  | .punct '(' | .punct '[' | .punct '{' => true
  -- A constructor on its own line can start the next match arm.
  -- A lowercase field or method still belongs to the preceding value.
  | .punct '.' => (rest.dropWhile Char.isWhitespace).head?.any (fun c => c.isUpper || c == '{')
  | .op .sub => rest.head?.any (!·.isWhitespace)
  | .punct _ | .op _ | .number _ | .word _ | .arrow | .arm | .coalesce | .boundary
  | .update _ => false

-- Blood's control_value stops at a newline even when the next token
-- is an identifier. Preserve this boundary without duplicating a
-- delimiter boundary that the ordinary scanner already emitted.
private def controlTail (t : Token) (rest : List Char) (tokens : List Token) : List Token :=
  if t = .word "break" ∨ t = .word "return" then
    match tokens with
    | .boundary :: _ => tokens
    | _ =>
      match rest.dropWhile (fun c => c.isWhitespace && c != '\n') with
      | '\n' :: _ | '/' :: '/' :: _ => .boundary :: tokens
      | _ => tokens
  else tokens

private def scan : Nat → Bool → List Char → Option (List Token)
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, gap, '/' :: '/' :: rest => scan n gap (rest.dropWhile (· != '\n'))
  | n+1, gap, c :: rest => do
    if c.isWhitespace then scan n (gap || c == '\n') rest
    else
      let (token, more) ← next c rest
      let tail := token :: controlTail token more (← scan n false more)
      return if gap && startsTerm token more then .boundary :: tail else tail

/-- Lex a fragment, skipping whitespace and line comments. No fuel bound
can successfully truncate a nonempty suffix. -/
def lex (text : String) : Option (List Token) := scan text.length false text.toList

end Blood.Surface
