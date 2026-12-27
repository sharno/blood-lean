import Blood.Surface.Lex

/-! A total parser for first-order value functions. The precedence table
and the constructor restriction before a control-flow brace follow
Blood's syntax/parse/expr. Pattern coverage and typing are separate. -/
namespace Blood.Surface

private abbrev Tokens := List Token
private abbrev Parser (α : Type) := Tokens → Option (α × Tokens)

-- A period cannot occur in an identifier token. Keeping the full path
-- in the type name distinguishes blood.cfg.Step from blood.PathStep.
private def typeName (name : String) : Parser String
  | .punct '.' :: .word field :: rest => typeName (name ++ "." ++ field) rest
  | rest => some (name, rest)

-- As in syntax/parse/type.blood's type_gt, consume just one closing
-- angle in a type context. Arithmetic still sees the original >> or >=.
private def closeAngle : Tokens → Option Tokens
  | .op .gt :: tail => some tail
  | .op .shr :: tail => some (.op .gt :: tail)
  | .op .ge :: tail => some (.punct '=' :: tail)
  | _ => none

private def ty : Nat → Parser Ty
  | 0, _ => none
  | n+1, .punct '(' :: rest => do
    let (a, .punct ',' :: second) ← ty n rest | none
    let (b, .punct ')' :: tail) ← ty n second | none
    return (.pair a b, tail)
  | n+1, .punct '[' :: rest => do
    let (elem, .punct ']' :: tail) ← ty n rest | none
    return (.slice elem, tail)
  | n+1, .word first :: more => do
    let (name, rest) ← typeName first more
    if let .op .lt :: input := rest then
      let (arg, after) ← ty n input
      match after with
      | .punct ',' :: second =>
        let (last, endArgs) ← ty n second
        return (.app2 name arg last, ← closeAngle endArgs)
      | _ => return (.app name arg, ← closeAngle after)
    return (.named name, rest)
  | _+1, _ => none

private def annotation (input : Tokens) : Option (Option Ty × Tokens) := do
  if let .punct ':' :: rest := input then
    let (t, tail) ← ty 8 rest
    return (some t, tail)
  return (none, input)

private def separated {α : Type} (parse : Parser α) (close : Char) : Nat → Parser (List α)
  | 0, _ => none
  | n+1, input => do
    if let .punct c :: rest := input then
      if c = close then return ([], rest)
    let (x, .punct c :: rest) ← parse input | none
    if c = close then return ([x], rest)
    guard (c == ',')
    let (xs, tail) ← separated parse close n rest
    return (x :: xs, tail)

/-- A brace after a condition begins its block. In an ordinary expression
it may introduce the fields of a constructed record. -/
private inductive Position where
  | condition
  | value

-- Blood only permits a final unguarded _ => ? in a catch.
private inductive Dispatch where
  | cases
  | handlers

private structure Rules where
  expr : Position → Nat → Parser Expr
  block : Parser Expr
  arms : Dispatch → Parser Arms

private def component (sub : Rules) : Parser (Option (String × Expr))
  | .punct '.' :: .punct '.' :: rest => some (none, rest)
  | .word key :: .punct ':' :: rest => do
    let (value, tail) ← sub.expr .value 0 rest
    return (some (key, value), tail)
  | .word key :: rest => some (some (key, .var key), rest)
  | _ => none

private def fieldList : List (Option (String × Expr)) → Option Fields
  | [] => some .nil
  | [none] => some .rest
  | none :: _ :: _ => none
  | some (key, value) :: rest => (fieldList rest).map (.cons key value)

-- Distinguish explicit type arguments followed by a call from the
-- comparison operators. The ordinary precedence parser retains the
-- original tokens when this lookahead does not form a type list.
private def arguments : Nat → Parser (List Ty)
  | 0, _ => none
  | n+1, input => do
    let (t, rest) ← ty 8 input
    match rest with
    | .op .gt :: after@(.punct '(' :: _) => return ([t], after)
    | .punct ',' :: more =>
      let (tail, after) ← arguments n more
      return (t :: tail, after)
    | _ => none

private def suffix (sub : Rules) (pos : Position) : Nat → Expr → Parser Expr
  | 0, _, _ => none
  | _+1, _, .punct '?' :: .punct '?' :: _ => none
  | n+1, lhs, .punct '?' :: rest => suffix sub pos n (.propagate lhs) rest
  | n+1, lhs, .punct '.' :: .word key :: rest =>
    suffix sub pos n (.field lhs key) rest
  | n+1, lhs, input@(.op .lt :: rest) =>
    match arguments (n+1) rest with
    | some (types, tail) => suffix sub pos n (.typeArgs lhs types) tail
    | none => some (lhs, input)
  | n+1, lhs, .punct '(' :: rest => do
    let (args, tail) ← separated (sub.expr .value 0) ')' (n+1) rest
    suffix sub pos n (.call lhs (args.foldr Args.cons .nil)) tail
  | n+1, lhs, .punct '[' :: rest => do
    let (index, .punct ']' :: tail) ← sub.expr .value 0 rest | none
    suffix sub pos n (.index lhs index) tail
  | n+1, lhs, .punct '{' :: rest =>
    match pos with
    | .condition => some (lhs, .punct '{' :: rest)
    | .value => do
      let (fields, tail) ← separated (component sub) '}' (n+1) rest
      let entries ← fieldList fields
      suffix sub pos n (.record lhs entries) tail
  | _+1, lhs, rest => some (lhs, rest)

private def unary (sub : Rules) (pos : Position) (op : PrefixOp) : Parser Expr := fun rest => do
  let (e, tail) ← sub.expr pos 12 rest
  return (.unary op e, tail)

private def conditional (sub : Rules) : Parser Expr := fun input => do
  let (test, .punct '{' :: yes) ← sub.expr .condition 0 input | none
  let (left, rest) ← sub.block yes
  let .word "else" :: alt := rest | return (.branch test left .skip, rest)
  let (right, tail) ← match alt with
    | .punct '{' :: no => sub.block no
    | .word "if" :: _ => sub.expr .value 0 alt
    | _ => none
  return (.branch test left right, tail)

private def collection (sub : Rules) : Parser Expr
  | .punct ']' :: tail => some (.vector .nil, tail)
  | input => do
    let (item, rest) ← sub.expr .value 0 input
    match rest with
    | .word "for" :: .word name :: .word "in" :: source =>
      let (items, more) ← sub.expr .value 0 source
      match more with
      | .punct ']' :: tail => return (.comprehension name items item, tail)
      | .punct '.' :: .punct '.' :: high =>
        let (hi, .punct ']' :: tail) ← sub.expr .value 0 high | none
        return (.rangeMap name items hi item, tail)
      | _ => none
    | .punct ',' :: more =>
      let (xs, tail) ← separated (sub.expr .value 0) ']' 64 more
      return (.vector (.cons item (xs.foldr Args.cons .nil)), tail)
    | .punct ']' :: tail => return (.vector (.cons item .nil), tail)
    | _ => none

private def forLoop (sub : Rules) (name : String) : Parser Expr := fun input => do
  let (note, .word "in" :: rest) ← annotation input | none
  let (first, more) ← sub.expr .condition 0 rest
  match more with
  | .punct '{' :: inside =>
    guard note.isNone
    let (body, after) ← sub.block inside
    return (.forEach name first body, after)
  | .punct '.' :: .punct '.' :: high =>
    let (hi, .punct '{' :: inside) ← sub.expr .condition 0 high | none
    let (body, after) ← sub.block inside
    return (.rangeLoop name note first hi body, after)
  | _ => none

private def primary (sub : Rules) (pos : Position) : Parser Expr
  | .word "try" :: .punct '{' :: inside => do
    let (body, .word "catch" :: .punct '{' :: cases) ← sub.block inside | none
    let (handlers, tail) ← sub.arms .handlers cases
    return (.handle body handlers, tail)
  | .word "loop" :: .punct '(' :: .word name :: rest => do
    let (note, .punct '=' :: start) ← annotation rest | none
    let (init, .punct ')' :: .punct '{' :: inside) ← sub.expr .value 0 start | none
    let (body, tail) ← sub.block inside
    return (.iterate name note init body, tail)
  | .word "loop" :: .punct '{' :: inside => do
    let (body, rest) ← sub.block inside
    return (.forever body, rest)
  | .word "fail" :: rest => do
    let (value, tail) ← sub.expr pos 0 rest
    return (.raise value, tail)
  | .op .bitOr :: .word name :: .op .bitOr :: rest => do
    let (body, tail) ← sub.expr pos 0 rest
    return (.lambda name body, tail)
  | .word "for" :: .word name :: rest => do
    let (loop, .word "else" :: .punct '{' :: alt) ← forLoop sub name rest | none
    let (fallback, tail) ← sub.block alt
    return (.loopElse loop fallback, tail)
  | .word "move" :: rest => do
    let (value, tail) ← sub.expr pos (Op.mul.level + 1) rest
    return (.byMove value, tail)
  | .word "mut" :: rest => do
    let (place, after) ← sub.expr pos (Op.mul.level + 1) rest
    match place with
    | .var .. | .field .. | .index .. => return (.byMut place, after)
    | _ => none
  | .punct '[' :: rest => collection sub rest
  | .punct '.' :: .word name :: rest => some (.implicitTag name, rest)
  | .word "if" :: rest => conditional sub rest
  | .word "match" :: rest => do
    let (subject, .punct '{' :: cases) ← sub.expr .condition 0 rest | none
    let (arms, tail) ← sub.arms .cases cases
    return (.casesOf subject arms, tail)
  | .punct '(' :: .punct ')' :: rest => some (.unitValue, rest)
  | .punct '(' :: rest => do
    let (e, more) ← sub.expr .value 0 rest
    match more with
    | .punct ')' :: tail => return (e, tail)
    | .punct ',' :: rhs => do
      let (r, .punct ')' :: tail) ← sub.expr .value 0 rhs | none
      return (.pair e r, tail)
    | _ => none
  | .op .sub :: rest => unary sub pos .neg rest
  | .punct '!' :: rest => unary sub pos .not rest
  | .punct '~' :: rest => unary sub pos .bitNot rest
  | .word "Option" :: .op .lt :: rest => do
    let (t, endArgs) ← ty 8 rest
    return (.specialize "Option" t, ← closeAngle endArgs)
  | .word name :: rest => some (.var name, rest)
  | .number literal :: rest => some (.number literal, rest)
  | _ => none

-- After an `is` test, an explicit field binding belongs to the
-- pattern. The following brace begins the body of the conditional.
private def patternAfterIs (sub : Rules) (pos : Position) : Parser Expr := fun input => do
  let (tag, rest) ← sub.expr pos Op.bitOr.level input
  match pos, rest with
  | .condition, .punct '{' :: .word name :: .punct '}' :: tail@(.punct '{' :: _) =>
    return (.record tag (.cons name (.var name) .nil), tail)
  | .condition, .punct '{' :: .word name :: .punct '}' :: tail@(.op .and :: _) =>
    return (.record tag (.cons name (.var name) .nil), tail)
  | .condition, .punct '{' :: fields@(.word _ :: .punct ':' :: _) => do
    let (items, tail) ← separated (component sub) '}' 64 fields
    return (.record tag (← fieldList items), tail)
  | _, _ => return (tag, rest)

private def binary (sub : Rules) (pos : Position) (floor : Nat) : Nat → Expr → Parser Expr
  | 0, _, _ => none
  | n+1, lhs, input => do
    -- The upstream PRATT_IS_LEVEL lies between && and ==. A pattern
    -- can itself contain alternatives separated by a single pipe.
    if let .word "is" :: rest := input then
      if floor ≤ 3 then
        let (pattern, more) ← patternAfterIs sub pos rest
        return ← binary sub pos floor n (.isTag lhs pattern) more
      return (lhs, input)
    if let .op op :: rest := input then
      if floor ≤ op.level then
        let (rhs, more) ← sub.expr pos (op.level+1) rest
        binary sub pos floor n (.binary op lhs rhs) more
      else return (lhs, input)
    else return (lhs, input)

private def start : Tokens → Tokens
  | .boundary :: rest => rest
  | other => other

private def expression (sub : Rules) (fuel : Nat) (pos : Position) (floor : Nat) :
    Parser Expr := fun input => do
  let (base, rest) ← primary sub pos (start input)
  let (head, more) ← suffix sub pos fuel base rest
  let (value, tail) ← binary sub pos floor fuel head more
  -- Retain the boundary until the outer operator chain has finished.
  return (value, if floor = 0 then start tail else tail)

private def afterStatement : Tokens → Tokens
  | .punct ';' :: tail => tail
  | tail => tail

-- A control operand must start on the same line. Keep a value after
-- `?? break` attached to that failure path, including inside for-else.
private def controlValue (sub : Rules) : Parser Expr
  | .boundary :: tail => some (.skip, tail)
  | rest@(.punct '}' :: _) | rest@(.punct ';' :: _) | rest@(.punct ',' :: _)
  | rest@(.punct ')' :: _) => some (.skip, rest)
  | rest => sub.expr .value 0 rest

-- The early return belongs to the right-hand side, so it must be
-- consumed before continuing with the next statement in this scope.
private def rightHand (sub : Rules) : Parser Expr := fun input => do
  let (x, rest) ← sub.expr .value 0 input
  match rest with
  | .coalesce :: .word "return" :: alt =>
    let (value, tail) ← controlValue sub alt
    return (.orReturn x value, tail)
  | _ => return (x, rest)

private def finalExpr (sub : Rules) : Parser Expr := fun input => do
  let (e, .punct '}' :: rest) ← sub.expr .value 0 input | none
  return (e, rest)

private def continueBlock (sub : Rules) (first : Expr) : Parser Expr
  | .punct '}' :: tail => some (first, tail)
  | rest => do
    let (tail, more) ← sub.block (afterStatement rest)
    match first with
    | .branch test (.leave result) .skip => return (.early test result tail, more)
    | _ => return (.sequence first tail, more)

private def statements (sub : Rules) : Parser Expr
  | .punct '}' :: rest => some (.skip, rest)
  | .word "loop" :: .punct '{' :: inside => do
    let (body, after) ← sub.block inside
    continueBlock sub (.forever body) after
  | .word "errdefer" :: rest => do
    let (action, after) ← sub.expr .value 0 rest
    let (tail, more) ← sub.block (afterStatement after)
    return (.errdefer action tail, more)
  | .word "break" :: result => do
    let (value, rest) ← controlValue sub result
    continueBlock sub (.breakWith value) rest
  | .word "continue" :: .punct '}' :: rest => some (.next, rest)
  | .word "continue" :: .punct '(' :: rest => do
    let (arg, .punct ')' :: .punct '}' :: tail) ← sub.expr .value 0 rest | none
    return (.recur arg, tail)
  | .word "while" :: rest => do
    let (test, .punct '{' :: inside) ← sub.expr .condition 0 rest | none
    let (body, after) ← sub.block inside
    continueBlock sub (.whileLoop test body) after
  | .word "for" :: .word name :: rest => do
    let (loop, more) ← forLoop sub name rest
    -- A final for-else is itself the block's value. Treating the else as
    -- a separate record expression would also parse a one-word fallback.
    match more with
    | .word "else" :: .punct '{' :: inside =>
      let (fallback, tail) ← sub.block inside
      continueBlock sub (.loopElse loop fallback) tail
    | _ => continueBlock sub loop more
  | .word "return" :: result => do
    let (value, rest) ← controlValue sub result
    continueBlock sub (.leave value) rest
  | .word "let" :: .punct '(' :: .word left :: .punct ',' :: .word right ::
      .punct ')' :: .punct '=' :: rest => do
    let (value, after) ← rightHand sub rest
    let (tail, more) ← sub.block (afterStatement after)
    return (.bindPair left right value tail, more)
  | .word "let" :: .punct '.' :: .word "Some" :: .punct '(' :: .punct '(' ::
      .word left :: .punct ',' :: .word right :: .punct ')' :: .punct ')' :: .punct '=' :: rest => do
    let (value, .word "else" :: .punct '{' :: alt) ← sub.expr .value 0 rest | none
    let (fallback, after) ← sub.block alt
    let (tail, more) ← sub.block (afterStatement after)
    return (.unpackPair left right value fallback tail, more)
  | .word "let" :: .word owner :: .punct '.' :: rest => do
    let (pattern, .punct '=' :: rhs) ← sub.expr .value 0 (.word owner :: .punct '.' :: rest)
      | none
    let (value, .word "else" :: .punct '{' :: .word "return" :: alt) ← sub.expr .value 0 rhs
      | none
    let (fallback, after) ← finalExpr sub alt
    let (tail, more) ← sub.block (afterStatement after)
    return (.destructure pattern value fallback tail, more)
  | .word "let" :: .punct '.' :: .word "Some" :: .punct '(' :: .word key ::
    .punct ')' :: .punct '=' :: rest => do
    let (value, .word "else" :: .punct '{' :: alt) ← sub.expr .value 0 rest | none
    let (fallback, after) ← sub.block alt
    let (tail, more) ← sub.block (afterStatement after)
    match fallback with
    | .leave answer => return (.unpack key value answer tail, more)
    | _ => return (.unpackBlock key value fallback tail, more)
  | .word "let" :: .punct '.' :: .word ctor :: .punct '{' :: rest => do
    let (pattern, .punct '=' :: rhs) ←
      sub.expr .value 0 (.punct '.' :: .word ctor :: .punct '{' :: rest) | none
    let (value, .word "else" :: .punct '{' :: .word "return" :: alt) ← sub.expr .value 0 rhs
      | none
    let (fallback, after) ← finalExpr sub alt
    let (tail, more) ← sub.block (afterStatement after)
    return (.destructure pattern value fallback tail, more)
  | .word "let" :: .word name :: rest => do
    let (type, .punct '=' :: rhs) ← annotation rest | none
    let (value, after) ← rightHand sub rhs
    match name, type, after with
    | "_", none, .coalesce :: .word "break" :: tail =>
      let (.skip, more) ← controlValue sub tail | none
      continueBlock sub (.discardOrBreak value) more
    | _, _, _ =>
      let (tail, more) ← sub.block (afterStatement after)
      return (.bind name type value tail, more)
  | .word name :: .punct '=' :: rest => do
    let (value, after) ← rightHand sub rest
    match after with
    | .coalesce :: .word "break" :: tail =>
      let (fallback, more) ← controlValue sub tail
      continueBlock sub (.assign name (.orBreak value fallback)) more
    | _ => continueBlock sub (.assign name value) after
  | input@(.word "if" :: _) | input@(.word "match" :: _) | input@(.word "try" :: _) => do
    let (value, after) ← sub.expr .value 0 input
    continueBlock sub value after
  | input => do
    let (value, after) ← sub.expr .value 0 input
    match value, after with
    | .var _, .update op :: rhs | .field .., .update op :: rhs | .index .., .update op :: rhs =>
      let (delta, tail) ← sub.expr .value 0 rhs
      continueBlock sub (.update op value delta) tail
    | .field .., .punct '=' :: rhs | .index .., .punct '=' :: rhs =>
      let (newValue, tail) ← sub.expr .value 0 rhs
      continueBlock sub (.store value newValue) tail
    | .call .., .coalesce :: .word "assert" :: rest =>
      let (condition, tail) ← sub.expr .value 0 rest
      continueBlock sub (.orAssert value condition) tail
    | .call .., _ | .propagate .., _ | .iterate .., _ => continueBlock sub value after
    | _, .punct '}' :: rest => return (value, rest)
    | _, _ => none

private def arms (sub : Rules) (dispatch : Dispatch) : Parser Arms
  | .punct '}' :: tail => some (.nil, tail)
  | .word "_" :: .arm :: .punct '?' :: .punct '}' :: tail
  | .word "_" :: .arm :: .punct '?' :: .punct ',' :: .punct '}' :: tail =>
    match dispatch with
    | .handlers => some (.forward, tail)
    | .cases => none
  | input => do
    let (key, clause) ← sub.expr .value 0 input
    let (make, body) ← match clause with
      | .arm :: rest => some (Arms.cons key, rest)
      | .word "if" :: rest => do
        let (test, .arm :: body) ← sub.expr .value 0 rest | none
        pure (Arms.guarded key test, body)
      | _ => none
    let (value, more) ← match start body with
      | .punct '{' :: rest => sub.block rest
      | .word "break" :: rest => do
        let (value, tail) ← controlValue sub rest
        pure (Expr.breakWith value, tail)
      | .word "continue" :: rest => some (.next, rest)
      | .word "return" :: rest => do
        let (value, tail) ← controlValue sub rest
        pure (Expr.leave value, tail)
      | _ => sub.expr .value 0 body
    let rest := match more with
      | .punct ',' :: tail => tail
      | _ => more
    let (tail, result) ← sub.arms dispatch rest
    return (make value tail, result)

-- A smaller layer parses every nested expression, branch or subsequent
-- statement. Exhaustion is failure, even in the middle of a suffix.
private def rules : Nat → Rules
  | 0 => ⟨fun _ _ _ => none, fun _ => none, fun _ _ => none⟩
  | n+1 =>
    let sub := rules n
    ⟨expression sub (n+1), statements sub, arms sub⟩

private def parameter : Parser (String × Ty)
  | .word "move" :: .word name :: .punct ':' :: rest => do
    let (t, tail) ← ty 8 rest
    return ((name, .moving t), tail)
  | .word "mut" :: .word name :: .punct ':' :: rest => do
    let (t, tail) ← ty 8 rest
    return ((name, .mutable t), tail)
  | .word name :: .punct ':' :: rest => do
    let (t, tail) ← ty 8 rest
    return ((name, t), tail)
  | _ => none

private def withVisibility (sub : Rules) (visibility : Visibility) : Parser Function
  | .word "fn" :: .word first :: more => do
    let (name, .punct '(' :: tail) ← typeName first more | none
    let (params, result) ← separated parameter ')' 64 tail
    let (type, after) ← (match result with
      | .arrow :: rest => ty 8 rest
      | _ => some (Ty.unit, result))
    let (wrap, after) ← match after with
      | .word "fails" :: .punct '{' :: errors => do
        let (first :: others, tail) ← separated (ty 8) '}' 64 errors | none
        pure (Expr.fails first others, tail)
      | _ => pure (id, after)
    let (body, rest) ← match after with
      | .punct '{' :: inside => sub.block inside
      | .word "requires" :: prop => do
        let (test, .punct '{' :: inside) ← sub.expr .condition 0 prop | none
        let (code, tail) ← sub.block inside
        pure (Expr.requires test code, tail)
      | _ => none
    return (⟨visibility, name, params, type, wrap body⟩, rest)
  | _ => none

private def declaration (sub : Rules) : Parser Function
  -- Inlining changes no source-level parameter or result.
  | .punct '@' :: .word "inline" :: .word "priv" :: rest => withVisibility sub .priv rest
  | .word "pub" :: rest => withVisibility sub .pub rest
  | .word "priv" :: rest => withVisibility sub .priv rest
  | _ => none

private def methods (sub : Rules) : Nat → Tokens → Option (List Function)
  | 0, _ => none
  | _ + 1, [.punct '}'] => some []
  | n + 1, input => do
    let (fn, rest) ← withVisibility sub .method input
    return fn :: (← methods sub n rest)

/-- Read a complete implementation of a named standard trait. -/
def parseImpl (text : String) (depth : Nat := 64) : Option (String × String × List Function) := do
  let .word "impl" :: .word "std" :: .punct '.' :: .word trait ::
      .word "for" :: .word owner :: .punct '{' :: rest ← lex text | none
  return (trait, owner, ← methods (rules depth) depth rest)

/-- Parse a single expression without ignoring any extra tokens. -/
def parseExpr (text : String) (depth : Nat := 64) : Option Expr := do
  let (e, []) ← (rules depth).expr .value 0 (← lex text) | none
  return e

/-- Check an individual method, excluding any separate attributes. -/
def parseMethod (text : String) (depth : Nat := 64) : Option Function := do
  let (decl, []) ← withVisibility (rules depth) .method (← lex text) | none
  return decl

/-- Parse one full declaration without trailing tokens. -/
def parse (text : String) (depth : Nat := 64) : Option Function := do
  let (decl, []) ← declaration (rules depth) (← lex text) | none
  return decl

end Blood.Surface
