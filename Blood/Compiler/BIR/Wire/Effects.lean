import Blood.Compiler.BIR.Wire.Place

namespace Blood.Compiler.BIR.Wire
open Codec

/-- A direct or derived loan has one of two permissions. -/
inductive Permission where
  /-- Shared access. -/
  | view
  /-- Exclusive access. -/
  | mut
deriving Repr, DecidableEq

/-- The static operation associated with an instruction, its boundary
or a control-flow edge. The tag determines all valid payload fields. -/
inductive Effect where
  /-- Read through a loan. -/
  | read (dst : Id .reg) (mem : Access) (loan : Id .loan)
  /-- Move out of storage. -/
  | take (dst : Id .reg) (mem : Access)
  /-- Copy a place. -/
  | copy (dst : Id .reg) (mem : Access)
  /-- Copy a register with explicit mode. -/
  | copyReg (dst : Id .reg) (src : Use)
  /-- Loan from memory. -/
  | lend (loan : Id .loan) (mem : Access) (kind : Permission) (parent : Option (Id .loan))
  /-- Loan from a register. -/
  | lendValue (loan : Id .loan) (src : Id .reg) (parent : Option (Id .loan))
  /-- Close a loan. -/
  | finish (loan : Id .loan)
  /-- Store into an empty place. -/
  | fill (mem : Access) (src : Use)
  /-- Overwrite an occupied place. -/
  | replace (mem : Access) (src : Use)
  /-- Destroy an owned place with optional flag and reuse token. -/
  | drop (mem : Access) (guard reuse : Option (Fin (2^32)))
  /-- Release a register. -/
  | dropValue (src : Use)
  /-- Retire storage at lexical scope exit. -/
  | scopeEnd (locals : List (Id .slot))
  /-- Start a paired runtime-cell edit. -/
  | beginEdit (dst : Id .reg) (mem : Access) (pair : Fin (2^32))
  /-- Commit a paired runtime-cell edit. -/
  | commitEdit (pair : Fin (2^32)) (mem : Access) (src : Use)
deriving Repr, DecidableEq

/-- Full v30 ownership opcode table. -/
def effect : Codec Effect :=
  let reg := idOf .reg
  let loan := idOf .loan
  let mode : Codec Permission := enumeration [.view, .mut]
  let read := reg ⊗ access ⊗ loan
  let retrieve := reg ⊗ access
  let lend := loan ⊗ access ⊗ mode ⊗ loan.optional
  let lendValue := loan ⊗ reg ⊗ loan.optional
  let drop := access ⊗ small.optional ⊗ small.optional
  let store := access ⊗ use
  let beginEdit := reg ⊗ access ⊗ small
  let commit := small ⊗ store
  tagged (fun
    | .read r m l => 0 :: read.pack (r, m, l)
    | .take r m => 1 :: retrieve.pack (r, m)
    | .copy r m => 2 :: retrieve.pack (r, m)
    | .copyReg r src => 3 :: (reg ⊗ use).pack (r, src)
    | .lend l m k p => 4 :: lend.pack (l, m, k, p)
    | .lendValue l r p => 5 :: lendValue.pack (l, r, p)
    | .finish l => 6 :: loan.pack l
    | .fill m src => 7 :: store.pack (m, src)
    | .replace m src => 8 :: store.pack (m, src)
    | .drop m g t => 9 :: drop.pack (m, g, t)
    | .dropValue src => 10 :: use.pack src
    | .scopeEnd xs => 11 :: (idOf .slot).vector.pack xs
    | .beginEdit r m k => 12 :: beginEdit.pack (r, m, k)
    | .commitEdit k m src => 13 :: commit.pack (k, m, src)) fun
    | 0 => arm read (fun (r, m, l) => .read r m l)
    | 1 => arm retrieve (fun (r, m) => .take r m)
    | 2 => arm retrieve (fun (r, m) => .copy r m)
    | 3 => arm (reg ⊗ use) (fun (r, src) => .copyReg r src)
    | 4 => arm lend (fun (l, m, k, p) => .lend l m k p)
    | 5 => arm lendValue (fun (l, r, p) => .lendValue l r p)
    | 6 => arm loan .finish
    | 7 => arm store (fun (m, src) => .fill m src)
    | 8 => arm store (fun (m, src) => .replace m src)
    | 9 => arm drop (fun (m, g, t) => .drop m g t)
    | 10 => arm use .dropValue
    | 11 => arm (idOf .slot).vector .scopeEnd
    | 12 => arm beginEdit (fun (r, m, k) => .beginEdit r m k)
    | 13 => arm commit (fun (k, m, src) => .commitEdit k m src)
    | _ => reject

/-- Role assigned to a temporary register. -/
inductive RegOwn where
  /-- Ordinary bits or untracked storage. -/
  | plain
  /-- Owned value. -/
  | owned
  /-- Derived from the given loan. -/
  | borrowed (loan : Id .loan)
  /-- Static lifetime. -/
  | permanent
deriving Repr, DecidableEq

/-- Role assigned to an addressable slot. -/
inductive SlotOwn where
  /-- Ordinary storage. -/
  | ordinary
  /-- Temporary storage tied to a lender. -/
  | lendingTemp (loan : Id .loan)
  /-- Lexically scoped owner. -/
  | lexical
  /-- Special runtime cell cleanup storage. -/
  | cellDrop
deriving Repr, DecidableEq

/-- The same slot role is encoded in both slot and frame data. -/
def slotOwn : Codec SlotOwn :=
  tagged (fun
    | .ordinary => [0]
    | .lendingTemp n => 1 :: (idOf .loan).pack n
    | .lexical => [2]
    | .cellDrop => [3]) fun
    | 0 => constant .ordinary
    | 1 => arm (idOf .loan) .lendingTemp
    | 2 => constant .lexical
    | 3 => constant .cellDrop
    | _ => reject

/-- Borrowed registers carry their loan number. -/
def regOwn : Codec RegOwn :=
  tagged (fun
    | .plain => [0]
    | .owned => [1]
    | .borrowed n => 2 :: (idOf .loan).pack n
    | .permanent => [3]) fun
    | 0 => constant .plain
    | 1 => constant .owned
    | 2 => arm (idOf .loan) .borrowed
    | 3 => constant .permanent
    | _ => reject

/-- Effects before and after each instruction, together with exit and edge effects. -/
structure BlockEffects where
  /-- Per-instruction before and after lists. -/
  insts : List (List Effect × List Effect)
  /-- Register use at return. -/
  result : Option Use
  /-- Per-successor effects. -/
  edges : List (List Effect)
deriving Repr, DecidableEq

/-- The exact frames follow the function in its own byte slice. -/
structure Frames where
  /-- Per-slot modes. -/
  slots : List SlotOwn
  /-- Per-register modes. -/
  regs : List RegOwn
  /-- Total loans. -/
  loans : Fin (2^32)
  /-- Conditional drop locations. -/
  flags : List Place
  /-- Edit pair count. -/
  pairs : Fin (2^32)
  /-- Reuse token count. -/
  tokens : Fin (2^32)
  /-- Block effects. -/
  blocks : List BlockEffects
deriving Repr, DecidableEq

/-- Effect lists include their own counts, even when empty. -/
def blockEffects : Codec BlockEffects :=
  ((effect.vector ⊗ effect.vector).vector ⊗ use.optional ⊗ effect.vector.vector).record
    (fun (i, r, e) => ⟨i, r, e⟩) (fun b => (b.insts, b.result, b.edges))

/-- Function-level ownership metadata in wire order. -/
def frames : Codec Frames :=
  (slotOwn.vector ⊗ regOwn.vector ⊗ small ⊗ place.vector ⊗ small ⊗ small ⊗ blockEffects.vector).record
    (fun (s, r, l, f, p, t, b) => ⟨s, r, l, f, p, t, b⟩)
    (fun x => (x.slots, x.regs, x.loans, x.flags, x.pairs, x.tokens, x.blocks))

end Blood.Compiler.BIR.Wire
