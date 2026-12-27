/-! A projection of Blood's checked control-flow graphs and FactsSig.
Numbers are the compiler's own zero-based ordinals at this boundary.
A projection includes the field types the checker interned for the body.
The verifier must check references before treating them as typed IDs. -/
namespace Blood.Compiler

/-- Argument convention. -/
inductive Binder where
  /-- Borrow for reading. -/
  | view
  /-- Borrow for writing. -/
  | mut
  /-- Transfer the argument. -/
  | move
deriving DecidableEq

/-- All nineteen `TyNode` constructors. IDs here are raw table indices.
Sealed bodies and inference tables have different admission rules. -/
inductive Ty where
  /-- The unique empty value. -/
  | unit
  /-- No returning values. -/
  | never
  /-- Two truth values. -/
  | bool
  /-- A fixed-width integer. -/
  | int (signed : Bool) (bits : Nat)
  /-- Floating-point width. -/
  | float (bits : Nat)
  /-- A string. -/
  | text
  /-- Nominal slot path, forwarding status and generic type arguments. -/
  | named (slots : List Nat) (forwarded : Bool) (args : List Nat)
  /-- A generic type parameter in the current declaration. -/
  | param (index : Nat)
  /-- A borrowed sequence. -/
  | slice (elem : Nat)
  /-- A fixed-length array. -/
  | array (length elem : Nat)
  /-- Ordered item types. -/
  | tuple (items : List Nat)
  /-- Lane type and lane count. -/
  | simd (lane width : Nat)
  /-- An owned buffer. -/
  | buf (elem : Nat)
  /-- Noncapturing function signature. -/
  | fn (params : List (Binder × Nat)) (result : Nat)
  /-- Callback signature, with parameter conventions and failure forwarding. -/
  | closure (params : List (Binder × Nat)) (result : Nat) (forwards : Bool)
  /-- A shared borrow. -/
  | view (elem : Nat)
  /-- An exclusive borrow. -/
  | mut (elem : Nat)
  /-- A particular variant within a nominal definition. -/
  | variant (slots : List Nat) (forwarded : Bool) (index : Nat)
  /-- Unification variable in an unsealed checker table. -/
  | infer (variableId : Nat)
deriving DecidableEq

/-- Scope of a place in a single function. -/
inductive Root where
  /-- Formals precede ordinary locals. -/
  | local (id : Nat)
  /-- A compiler temporary. -/
  | temp (id : Nat)
  /-- The block introducing a region. -/
  | arena (block : Nat)
deriving DecidableEq

/-- Index operations on concrete places carry the index temporary. Summaries
replace it with unit, so a callee cannot name a caller's temporary. -/
inductive Step (ι : Type) where
  /-- A record or tuple field. -/
  | field (index : Nat)
  /-- A variant field. -/
  | payload (variant index : Nat)
  /-- An array or slice access. -/
  | index (atIndex : ι)
  /-- Through a stored borrow. -/
  | deref
  /-- A union member. -/
  | unionField (index : Nat)
deriving DecidableEq

/-- A summary cannot distinguish two indices. -/
def Step.element : Step Unit := .index ()

/-- Type of a single projection in the compiler's interned places. -/
structure Projection where
  /-- Source type. -/
  parent : Nat
  /-- Step as it appears in the body. -/
  step : Step Nat
  /-- Projected type. -/
  child : Nat
deriving DecidableEq

/-- A concrete access in an operation. -/
structure Place where
  /-- Base location. -/
  root : Root
  /-- Outermost step first. -/
  steps : List (Step Nat)
deriving DecidableEq

/-- The source-level form of an access. -/
inductive Use where
  /-- Request a shared loan. -/
  | view
  /-- Request exclusive access. -/
  | mut
  /-- Explicit transfer. -/
  | move
  /-- Let the compiler select the access mode. -/
  | value
  /-- Explicit copy. -/
  | copy
deriving DecidableEq

/-- The actual decision in the ownership pass. -/
inductive Release where
  /-- Read without transferring. -/
  | read
  /-- Remove the previous owner. -/
  | take
  /-- Duplicate a copyable value. -/
  | copy
  /-- The value can be discarded after use. -/
  | dropAfter
deriving DecidableEq

/-- A use site joined to the decision for that exact use ID. -/
structure Site where
  /-- Location accessed. -/
  place : Place
  /-- Requested mode. -/
  how : Use
  /-- Resolved mode. -/
  release : Release
deriving DecidableEq

/-- Operands already evaluated into registers or borrowed at the instruction. -/
inductive Arg where
  /-- A temporary operand. -/
  | temp (id : Nat)
  /-- An operand with its own access. -/
  | site (use : Site)
deriving DecidableEq

/-- The effective integer overflow policy after instruction overrides. -/
inductive Overflow where
  /-- Reject arithmetic overflow and large shift counts. -/
  | checked
  /-- Reduce results modulo the word size and mask shift counts. -/
  | wrap
deriving DecidableEq

/-- Binary operations taking two integer operands. -/
inductive Binary where
  /-- Sum. -/
  | add
  /-- Difference. -/
  | sub
  /-- Product. -/
  | mul
  /-- Quotient. -/
  | div
  /-- Remainder. -/
  | rem
  /-- Left shift. -/
  | shl
  /-- Unsigned right shift. -/
  | shr
  /-- Bitwise conjunction. -/
  | bitAnd
  /-- Bitwise disjunction. -/
  | bitOr
  /-- Bitwise exclusive or. -/
  | bitXor
  /-- Equal. -/
  | eq
  /-- Unequal. -/
  | ne
  /-- Less than. -/
  | lt
  /-- At most. -/
  | le
  /-- Greater than. -/
  | gt
  /-- At least. -/
  | ge
deriving DecidableEq

/-- Bits-only operations in the exported fragment. -/
inductive Scalar where
  /-- Literal bits, including the representation of unit. -/
  | bits (value : Nat)
  /-- A text constant with its bytes abstracted away. -/
  | text
  /-- Integer binary operation or comparison. -/
  | binary (op : Binary)
deriving DecidableEq

/-- Primitive operations with ownership-relevant arguments. -/
inductive Intrinsic where
  /-- Text length. -/
  | len
  /-- Text slice. -/
  | slice
  /-- Borrow a place. -/
  | lend
  /-- Tie a borrow to an owner. -/
  | borrow
  /-- Allocate a filled slice in the current arena. -/
  | regionSlice
  /-- Save the interrupt mask and enter cleanup. -/
  | unwindBegin
  /-- Restore the depth saved on cleanup entry. -/
  | unwindEnd
  /-- Explicit destruction introduced when interpreting BIR drops and
  replacing stores. The argument is an owned string temporary. -/
  | releaseText
deriving DecidableEq

/-- Shapes supported by the checked view constructors. -/
inductive Shape where
  /-- Destination type ID and field type IDs in declaration order.
  Each field has its own origin row. -/
  | record (typeId : Nat) (fields : List Nat)
  /-- One summary row covers all element indices. -/
  | array
deriving DecidableEq

/-- A signature path, relative to an argument. -/
structure ParamPath where
  /-- Formal argument number. -/
  input : Nat
  /-- Path with element indices erased. -/
  steps : List (Step Unit)
deriving DecidableEq

/-- Borrowing storage and forwarding the references held in it have different
substitution rules at a call. -/
inductive Source where
  /-- The argument is a lender. -/
  | storage (input : Nat) (path : List (Step Unit))
  /-- The argument forwards a lender. -/
  | held (input : Nat) (path : List (Step Unit))
deriving DecidableEq

/-- Access permitted through the result. -/
inductive LoanKind where
  /-- Observe only. -/
  | view
  /-- Exclusive access. -/
  | mut
deriving DecidableEq

/-- One potentially borrowing slot in a result. -/
structure ResultOrigin where
  /-- Which slot. -/
  output : List (Step Unit)
  /-- How the slot borrows. -/
  kind : LoanKind
  /-- Possible lenders. -/
  sources : List Source
deriving DecidableEq

/-- Facts consumed at a direct call, read from the operation's summary row. -/
structure Contract where
  /-- May-read paths by formal. -/
  reads : List (List ParamPath)
  /-- May-change paths by formal. -/
  changes : List (List ParamPath)
  /-- Result lenders per exit and per component. -/
  origins : List (List ResultOrigin)
deriving DecidableEq

/-- A direct non-generic call without evidence arguments. -/
structure Call where
  /-- A slot in the caller's dependency table. -/
  target : Nat
  /-- Evaluated arguments or activated sites. -/
  args : List Arg
  /-- The conventions attached to the instruction. -/
  modes : List Binder
  /-- The contract consumed while checking the caller. -/
  contract : Contract
deriving DecidableEq

/-- An operation in the checked CFG. -/
inductive Op where
  /-- Construct a closure at its literal index, with ordered capture operands. -/
  | closure (dst literal : Nat) (captures : List Site)
  /-- Invoke a closure-valued local. -/
  | invoke (dst localId : Nat) (args : List Arg) (modes : List Binder)
  /-- Read into a temporary using a resolved release. -/
  | read (dst : Nat) (site : Site)
  /-- Apply the resolved callee. -/
  | call (dst : Nat) (invocation : Call)
  /-- Write from a temporary. -/
  | fill (dst : Place) (src : Nat)
  /-- Construct a record or array from temporary operands in field order. -/
  | make (dst : Nat) (shape : Shape) (parts : List Nat)
  /-- Bind a matched place as a local. -/
  | bind (dst : Nat) (site : Site)
  /-- End the named local lifetimes. -/
  | scopeEnd (locals : List Nat)
  /-- Compute a scalar, possibly trapping on overflow. -/
  | pure (dst : Nat) (scalar : Scalar) (args : List Arg) (overflow : Overflow)
  /-- Apply a primitive. -/
  | intrinsic (dst : Nat) (kind : Intrinsic) (args : List Arg)
  /-- Introduce a region. -/
  | enter (arena : Nat)
  /-- Release a region. -/
  | leave (arena : Nat)
deriving DecidableEq

/-- How a basic block ends. -/
inductive Term where
  /-- Jump to a successor. -/
  | jump (target : Nat)
  /-- Test a temporary. -/
  | branch (cond yes no : Nat)
  /-- Return a value. -/
  | ret (value : Nat)
  /-- Propagate an error. -/
  | raise (row value : Nat)
  /-- Explicit abort. -/
  | trap
  /-- Missing arm of an exhaustive dispatch. -/
  | unreachable
deriving DecidableEq

/-- A sequence of operations and exactly one terminator. -/
structure Block where
  /-- Instructions in evaluation order. -/
  ops : List Op
  /-- Final control transfer. -/
  term : Term
deriving DecidableEq

/-- The fragment of a CheckedBody consumed by Lean. -/
structure Body where
  /-- Type table. -/
  types : List Ty
  /-- Typings of field and element projections. -/
  projections : List Projection
  /-- Conventions of the formal parameters. -/
  binders : List Binder
  /-- Local type indices, formals first. -/
  locals : List Nat
  /-- Type index for each temporary. -/
  temps : List Nat
  /-- Declared return type index. -/
  result : Nat
  /-- First block. -/
  entry : Nat
  /-- Block table. -/
  blocks : List Block
  /-- May-read paths by formal. -/
  reads : List (List ParamPath)
  /-- May-change paths by formal. -/
  changes : List (List ParamPath)
  /-- Loan sources by exit then output path. -/
  origins : List (List ResultOrigin)
  /-- Declared failure types in row order, as dependency slot paths. -/
  errors : List (List Nat)
deriving DecidableEq

/-- A function and its resolver environment within one compilation unit.
Definition ordinals only have meaning in that unit. -/
structure Decl where
  /-- Definition table ordinal. -/
  row : Nat
  /-- Resolve local slots to definition rows. -/
  slots : List Nat
  /-- The original graph and facts. -/
  body : Body
deriving DecidableEq

/-- One literal in the outer graph's closure table. -/
structure Literal where
  /-- Enclosing locals captured by the literal. -/
  captures : List Nat
  /-- Parameter numbers before the inner graph is renumbered. -/
  params : List Nat
  /-- Borrow or transfer for each capture. -/
  modes : List Binder
  /-- Inner local index to original local number. -/
  order : List Nat
  /-- Checked graph with captures preceding explicit parameters. -/
  body : Body
deriving DecidableEq

/-- A linked declaration and its table of one-level closure literals. -/
structure Procedure where
  /-- Enclosing declaration. -/
  outer : Decl
  /-- Literals indexed by the enclosing instructions. -/
  literals : List Literal
deriving DecidableEq

/-- A declaration in the cleanup fragment. The first parameter resolves
to a non-generic linear record. The field nodes come from the declaration
of that record, independently of the projections used by the body. -/
structure ResourceProc where
  /-- Resolved nominal row in the shared program. -/
  record : Nat
  /-- Complete field list of this record. -/
  fields : List Ty
  /-- Implementation and slot bindings. -/
  decl : Decl
deriving DecidableEq

/-- A resolved role in the scoped-task probe's definition table. -/
inductive TaskRole where
  /-- Scope frame type. -/
  | frame
  /-- Linear task handle type. -/
  | task
  /-- Submit the worker to this frame. -/
  | fork
  /-- Consume its handle and request cancellation. -/
  | cancel
  /-- Wait for all workers of a frame at scope exit. -/
  | join
  /-- A declaration with no role in this protocol. -/
  | other
deriving DecidableEq

/-- A parent graph with worker literals and named task dependencies. -/
structure ScopedProc where
  /-- Table indexed by resolved row, independent of call order. -/
  roles : List TaskRole
  /-- Parent and all worker bodies. -/
  proc : Procedure
deriving DecidableEq

end Blood.Compiler
