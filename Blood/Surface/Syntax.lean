/-! A surface language for the first-order expression fragment of Blood.
Names, qualified access, calls, early returns, and dispatch keys are
retained for comparison with typed source terms. -/
namespace Blood.Surface

/-- Binary operators in compiler/syntax/parse/expr/grammar.blood. -/
inductive Op where
  /-- Short-circuit alternative. -/
  | or
  /-- Short-circuit conjunction. -/
  | and
  /-- Value equality. -/
  | eq
  /-- Disequality. -/
  | ne
  /-- Strict lower comparison. -/
  | lt
  /-- Inclusive lower comparison. -/
  | le
  /-- Strict upper comparison. -/
  | gt
  /-- Inclusive upper comparison. -/
  | ge
  /-- Bitwise union. -/
  | bitOr
  /-- Bitwise exclusive disjunction. -/
  | bitXor
  /-- Bitwise intersection. -/
  | bitAnd
  /-- Left shift. -/
  | shl
  /-- Right shift. -/
  | shr
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Division. -/
  | div
  /-- Remainder. -/
  | rem
deriving DecidableEq, Repr

/-- Level 3 is reserved for the pattern test in the full grammar. -/
def Op.level : Op → Nat
  | .or => 1
  | .and => 2
  | .eq | .ne => 4
  | .lt | .le | .gt | .ge => 5
  | .bitOr => 6
  | .bitXor => 7
  | .bitAnd => 8
  | .shl | .shr => 9
  | .add | .sub => 10
  | .mul | .div | .rem => 11

/-- An operator before its single operand. -/
inductive PrefixOp where
  /-- Arithmetic negation. -/
  | neg
  /-- Boolean negation. -/
  | not
  /-- Bitwise complement. -/
  | bitNot
deriving DecidableEq, Repr

/-- Type names in the supported signature syntax. -/
inductive Ty where
  /-- No declared result type on a procedure. -/
  | unit
  /-- A name resolved in module scope. -/
  | named (name : String)
  /-- A unary type constructor applied to a type. -/
  | app (name : String) (arg : Ty)
  /-- Binary type constructor such as a map with separate key and value. -/
  | app2 (name : String) (left right : Ty)
  /-- An immutable slice. -/
  | slice (elem : Ty)
  /-- An exclusive parameter. The mode is part of its signature. -/
  | mutable (elem : Ty)
  /-- A formal that consumes the argument. -/
  | moving (elem : Ty)
  /-- A pair of independently typed values. -/
  | pair (first second : Ty)
deriving DecidableEq, Repr

mutual
/-- An expression or a value-producing sequence of statements. -/
inductive Expr where
  /-- Unresolved name. -/
  | var (name : String)
  /-- Original number token including a type suffix when present. -/
  | number (spelling : String)
  /-- A type argument following a name, as in Option<i64>. -/
  | specialize (name : String) (type : Ty)
  /-- Explicit type arguments on a call, possibly qualified. -/
  | typeArgs (head : Expr) (types : List Ty)
  /-- The exclusive argument marker in a call. -/
  | byMut (place : Expr)
  /-- An explicit transfer in a call. -/
  | byMove (value : Expr)
  /-- A literal unit value. -/
  | unitValue
  /-- A constructor whose type is supplied by its context. -/
  | implicitTag (name : String)
  /-- Test a value against a pattern. -/
  | isTag (value pattern : Expr)
  /-- Member selection, also used for qualified names. -/
  | field (base : Expr) (name : String)
  /-- Index selection. -/
  | index (base subscript : Expr)
  /-- Invocation including method calls. -/
  | call (callee : Expr) (args : Args)
  /-- A single borrowed parameter in an expression-bodied closure. -/
  | lambda (name : String) (body : Expr)
  /-- The nonempty list of declared failures is part of the source check. -/
  | fails (first : Ty) (others : List Ty) (body : Expr)
  /-- Raise a typed failure. -/
  | raise (error : Expr)
  /-- Propagate a callee's failure at this exact expression. -/
  | propagate (value : Expr)
  /-- Run an action if the remaining statements leave through a failure. -/
  | errdefer (action tail : Expr)
  /-- Tuple of two values. -/
  | pair (left right : Expr)
  /-- A vector display with its elements in evaluation order. -/
  | vector (elements : Args)
  /-- One output per item in the input collection. -/
  | comprehension (name : String) (collection item : Expr)
  /-- One output per index in a half-open range. -/
  | rangeMap (name : String) (lo hi item : Expr)
  /-- Named record literal in field order. -/
  | record (head : Expr) (fields : Fields)
  /-- Prefix operator. -/
  | unary (op : PrefixOp) (arg : Expr)
  /-- Two operands, grouped by precedence. -/
  | binary (op : Op) (left right : Expr)
  /-- Conditional with a value on each path. -/
  | branch (test yes no : Expr)
  /-- A conditional return followed by the remaining code. -/
  | early (test result tail : Expr)
  /-- A fresh local and the rest of its block. -/
  | bind (name : String) (type : Option Ty) (value tail : Expr)
  /-- Bind both projections after evaluating a pair exactly once. -/
  | bindPair (first second : String) (value tail : Expr)
  /-- A pair in Some binds both names. The fallback sees the old scope. -/
  | unpackPair (first second : String) (value fallback tail : Expr)
  /-- Bind the payload of Some or return on None. -/
  | unpack (name : String) (value fallback tail : Expr)
  /-- Unpack or execute an explicit fallback block, which may fail. -/
  | unpackBlock (name : String) (value fallback tail : Expr)
  /-- Dispatch on an expression with ordered patterns. -/
  | casesOf (subject : Expr) (arms : Arms)
  /-- An empty effect, e.g. the absent else of a statement. -/
  | skip
  /-- Replace an existing local. -/
  | assign (name : String) (value : Expr)
  /-- Update an indexed place or a field. -/
  | store (target value : Expr)
  /-- A compound write evaluates its target only once. -/
  | update (op : Op) (target value : Expr)
  /-- Evaluate an option, discard its payload or break on None. -/
  | discardOrBreak (option : Expr)
  /-- Handle a failed operation with an assertion. -/
  | orAssert (value condition : Expr)
  /-- Unwrap a present payload or return a fallback from this routine. -/
  | orReturn (value fallback : Expr)
  /-- Unwrap a present value or stop the loop. A bare break has fallback skip. -/
  | orBreak (value fallback : Expr)
  /-- A function precondition and the body to which it applies. -/
  | requires (condition body : Expr)
  /-- Exit the nearest loop with a value. -/
  | breakWith (value : Expr)
  /-- Repeat a block until it exits. -/
  | forever (body : Expr)
  /-- State passed explicitly through a single loop parameter. -/
  | iterate (name : String) (type : Option Ty) (initial body : Expr)
  /-- Tail transfer to the next iteration with fresh state. -/
  | recur (value : Expr)
  /-- A fallible block and ordered handlers for its errors. -/
  | handle (body : Expr) (handlers : Arms)
  /-- Return immediately from the surrounding procedure. -/
  | leave (value : Expr)
  /-- Skip the rest of this iteration. -/
  | next
  /-- Execute an effect and continue in the same scope. -/
  | sequence (first rest : Expr)
  /-- A half-open range with both bounds evaluated before the body. -/
  | rangeLoop (name : String) (type : Option Ty) (first limit body : Expr)
  /-- The expression produced when a loop completes without a break. -/
  | loopElse (loop fallback : Expr)
  /-- Iterate over a collection evaluated once on entry. -/
  | forEach (name : String) (collection body : Expr)
  /-- A pre-test loop. -/
  | whileLoop (test body : Expr)
  /-- Match or return, with the extracted fields in scope in the tail. -/
  | destructure (pattern value fallback tail : Expr)
deriving DecidableEq, Repr

/-- Call arguments, in evaluation order. -/
inductive Args where
  /-- No more arguments. -/
  | nil
  /-- A positional argument. -/
  | cons (head : Expr) (tail : Args)
deriving DecidableEq, Repr

/-- Initializers in source order. The spelling `{ lo }` expands to `{ lo: lo }`. -/
inductive Fields where
  /-- End of fields. -/
  | nil
  /-- Ignore the remaining fields in a record pattern. -/
  | rest
  /-- The next field. -/
  | cons (key : String) (value : Expr) (tail : Fields)
deriving DecidableEq, Repr

/-- Case alternatives. The typed term will require a complete dispatch. -/
inductive Arms where
  /-- No more alternatives. -/
  | nil
  /-- A final unguarded wildcard propagates the original failure. -/
  | forward
  /-- A pattern, its branch and the remaining alternatives. -/
  | cons (key body : Expr) (tail : Arms)
  /-- Conditional alternative. The guard can use pattern bindings. -/
  | guarded (key condition body : Expr) (tail : Arms)
deriving DecidableEq, Repr
end

/-- The visibility on a top-level function declaration. -/
inductive Visibility where
  /-- Exported from the namespace. -/
  | pub
  /-- Private to the namespace. -/
  | priv
  /-- Inside an implementation of a trait. -/
  | method
deriving DecidableEq, Repr

/-- A complete declaration with ordered parameters. -/
structure Function where
  /-- External visibility. -/
  visibility : Visibility
  /-- Name used by callers. -/
  name : String
  /-- Formal names paired with their source types. -/
  params : List (String × Ty)
  /-- Declared return type. -/
  result : Ty
  /-- Body with resolved operator grouping. -/
  body : Expr
deriving DecidableEq, Repr

end Blood.Surface
