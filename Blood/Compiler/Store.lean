import Blood.Compiler.Typing

/-! Ownership semantics for a fixed set of disjoint slots. Bit values are
abstract because ownership is checked on both sides of every branch. Owned
values carry identities and loans carry their actual origin. -/
namespace Blood.Compiler

/-- The difference between borrowing a place and forwarding a borrow
already held there is observable when the original holder goes away. -/
inductive Lender where
  /-- A direct loan is revoked when the place changes. -/
  | storage (place : Place)
  /-- The incoming handle may be copied without depending on the handle slot. -/
  | held (place : Place)
deriving DecidableEq

/-- A write to a handle slot does not revoke what that handle points into. -/
def Lender.affected (changed : Place → Bool) : Lender → Bool
  | .storage p => changed p
  | .held _ => false

/-- The ownership information in one allocated location. -/
inductive Cell (α : Type) where
  /-- No current value. -/
  | hole
  /-- An initialized scalar. -/
  | bits
  /-- Exactly one transferable resource. -/
  | owner (id : α)
  /-- A shared borrow. -/
  | loan (lender : Lender)
  /-- An aggregate consisting entirely of shared views, in field order. -/
  | package (shape : Shape) (sources : List Lender)
deriving DecidableEq

/-- One entry per allocated place, including uninitialized temporaries. -/
abbrev Store (α : Type) := List (Place × Cell α)

variable {α : Type}

/-- A hole cannot supply a value, even if the result would go unused. -/
def Cell.present : Cell α → Bool
  | .hole => false
  | .bits | .owner _ | .loan _ | .package .. => true

/-- A resource cannot be discarded by overwriting or leaving a scope. -/
def Cell.free : Cell α → Bool
  | .owner _ => false
  | .bits | .loan _ | .package .. | .hole => true

/-- Direct loans of affected storage become unusable, including across an
immediate replacement. Forwarded loans refer to their own external lenders. -/
def Cell.revoke (affected : Place → Bool) : Cell α → Cell α
  | .loan (.storage p) => if affected p then .hole else .loan (.storage p)
  | .loan (.held p) => .loan (.held p)
  | .package shape sources =>
    if sources.any (Lender.affected affected) then .hole else .package shape sources
  | .owner id => .owner id
  | .bits => .bits
  | .hole => .hole

/-- Invalidate every copy, regardless of which local currently holds it. -/
def Store.revoke (affected : Place → Bool) (s : Store α) : Store α :=
  s.map fun (p, v) => (p, v.revoke affected)

/-- Replace a single slot and return its old contents. There is no implicit
allocation on a miss. The address set remains fixed over a loop. -/
def Store.exchange (p : Place) (v : Cell α) : Store α → Option (Cell α × Store α)
  | [] => none
  | (q, old) :: rest =>
    if q = p then some (old, (q, v) :: rest)
    else (exchange p v rest).map fun (found, tail) => (found, (q, old) :: tail)

/-- A move revokes direct loans to the emptied slot. -/
def Store.take (p : Place) (s : Store α) : Option (Cell α × Store α) := do
  let (old, rest) ← exchange p .hole s
  if old.present then some (old, revoke (· == p) rest) else none

/-- A write invalidates previous loans and cannot silently drop an owner. -/
def Store.put (p : Place) (v : Cell α) (s : Store α) : Option (Store α) := do
  let (old, rest) ← exchange p v s
  if old.free then some (revoke (· == p) rest) else none

/-- A direct transfer may fail on either end. -/
def Store.move (src dst : Place) (s : Store α) : Option (Store α) := do
  let (v, rest) ← Store.take src s
  put dst v rest

/-- Read an occupied slot. -/
def Store.fetch (p : Place) (s : Store α) : Option (Cell α) :=
  (s.lookup p).filter Cell.present

/-- A shared read of an owner produces a loan. Copying the owner is illegal. -/
def Store.read (site : Site) (dst : Place) (s : Store α) : Option (Store α) := do
  match site.release with
  | .take => Store.move site.place dst s
  | .dropAfter => none
  | .read | .copy =>
    match ← fetch site.place s with
    | .owner _ =>
      if site.release == .read then put dst (.loan (.storage site.place)) s else none
    | .bits => put dst .bits s
    | .loan lender => put dst (.loan lender) s
    | .package shape sources => put dst (.package shape sources) s
    | .hole => none

/-- Lexical scope exit affects every field of every listed local. -/
def ending (ids : List Nat) (p : Place) : Bool :=
  match p.root with
  | .local i => decide (i ∈ ids)
  | .temp _ | .arena _ => false

/-- Clear dead slots and revoke their loans in surviving slots. -/
def Store.scopeEnd (ids : List Nat) : Store α → Option (Store α)
  | [] => some []
  | (p, v) :: rest => do
    let tail ← scopeEnd ids rest
    if ending ids p then
      if v.free then some ((p, .hole) :: tail) else none
    else some ((p, v.revoke (ending ids)) :: tail)

/-- Only initialized scalars may participate in arithmetic. -/
def Store.bits (s : Store α) (i : Nat) : Bool :=
  (fetch (temp i) s).any fun v => match v with
  | .bits => true
  | .loan _ | .owner _ | .package .. | .hole => false

/-- Evaluate the ownership effects of one scalar operation. -/
def Store.compute (s : Store α) (op : Scalar) (args : List Arg) : Bool :=
  match op, args with
  | .bits _, [] => true
  | .binary _, [.temp x, .temp y] => Store.bits s x && Store.bits s y
  | .bits _, _ | .text, _ | .binary _, _ => false

/-- Slicing a borrowed string propagates its lender. Slicing owned text
borrows the text's slot instead. -/
def Store.primitive (s : Store α) (op : Intrinsic) (args : List Arg) : Option (Cell α) :=
  match op, args with
  | .lend, [.site site] =>
    (fetch site.place s).map fun _ => .loan (.storage site.place)
  | .len, [.temp t] =>
    match fetch (temp t) s with
    | some (.owner _) | some (.loan _) => some .bits
    | some .hole | some .bits | some (.package ..) | none => none
  | .slice, [.temp t, .temp lo, .temp hi] =>
    if Store.bits s lo && Store.bits s hi then
      match fetch (temp t) s with
      | some (.owner _) => some (.loan (.storage (temp t)))
      | some (.loan source) => some (.loan source)
      | some .hole | some .bits | some (.package ..) | none => none
    else none
  | .lend, _ | .len, _ | .slice, _ | .borrow, _ | .regionSlice, _ |
    .unwindBegin, _ | .unwindEnd, _ | .releaseText, _ => none

/-- Collect a shared reference from each operand. A hole or owner cannot
be smuggled into a view package by claiming a view type for a temporary. -/
def Store.gather (s : Store α) (parts : List Nat) : Option (List Lender) :=
  parts.mapM fun i => match Store.fetch (temp i) s with
    | some (.loan lender) => some lender
    | some .hole | some .bits | some (.owner _) | some (.package ..) | none => none

/-- Ownership transfer after evaluating all index operands. -/
def transfer (op : Op) (s : Store α) : Option (Store α) :=
  match op with
  | .read dst site => Store.read site (temp dst) s
  | .fill dst src => Store.move (temp src) dst s
  | .make dst shape parts =>
    (Store.gather s parts).bind fun sources => Store.put (temp dst) (.package shape sources) s
  | .scopeEnd ids => Store.scopeEnd ids s
  | .pure dst scalar args _ =>
    if Store.compute s scalar args then Store.put (temp dst) .bits s else none
  | .intrinsic dst kind args =>
    (Store.primitive s kind args).bind fun v => Store.put (temp dst) v s
  | .call .. | .bind .. | .closure .. | .invoke .. | .enter _ | .leave _ => none

/-- Index registers are implicit operands in the projected places. -/
def Op.indices (op : Op) : List Nat :=
  op.touches.flatMap fun t => t.place.steps.filterMap fun step =>
    match step with
    | .index i => some i
    | .field _ | .deref | .payload .. | .unionField _ => none

/-- An uninitialized index is stuck even though summaries erase its value. -/
def execute (op : Op) (s : Store α) : Option (Store α) :=
  if op.indices.all (Store.bits s) then transfer op s else none

/-- Execute instructions in source evaluation order. -/
def sequence (ops : List Op) (s : Store α) : Option (Store α) :=
  ops.foldlM (fun current op => execute op current) s

/-- Check availability of the operand at a transfer. -/
def available (term : Term) (s : Store α) : Bool :=
  match term with
  | .branch cond .. => Store.bits s cond
  | .ret t | .raise _ t => (Store.fetch (temp t) s).isSome
  | .jump _ | .trap => true
  | .unreachable => false

/-- The value selected for return remains in its temporary at the boundary. -/
def runBlock (block : Block) (s : Store α) : Option (Store α) :=
  (sequence block.ops s).filter (available block.term)

end Blood.Compiler
