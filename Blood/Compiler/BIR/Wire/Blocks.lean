import Blood.Compiler.BIR.Wire.Instructions

namespace Blood.Compiler.BIR.Wire
open Codec

/-- All six terminal transfers in the supported formats. -/
inductive Terminator where
  /-- Jump to another block. -/
  | jump (target : Id .block)
  /-- Branch with optional profile weights. -/
  | branch (cond : Id .reg) (yes no : Id .block) (weights : Option (Fin (2^32) × Fin (2^32)))
  /-- Switch with ordered cases and a default. -/
  | switch (discr : Id .reg) (ty : ScalarKind) (cases : List (Word × Id .block)) (other : Id .block)
  /-- Return the register and retain its source origin. -/
  | ret (value : Id .reg) (source : Option (Id .origin))
  /-- Trap with a valid kind ordinal. -/
  | trap (kind : Fin 15) (source : Option (Id .origin))
  /-- Deliver an interrupt. -/
  | interrupt (source : Option (Id .origin))
deriving Repr, DecidableEq

/-- Terminator discriminants and payloads. -/
def terminator : Codec Terminator :=
  let target := idOf .block
  let origin := (idOf .origin).optional
  let branch := idOf .reg ⊗ target ⊗ target ⊗ (small ⊗ small).optional
  let select := idOf .reg ⊗ scalar ⊗ (word ⊗ target).vector ⊗ target
  let ret := idOf .reg ⊗ origin
  let trap := bounded 15 ⊗ origin
  tagged (fun
    | .jump j => 0 :: target.pack j
    | .branch c y n w => 1 :: branch.pack (c, y, n, w)
    | .switch r t cs d => 2 :: select.pack (r, t, cs, d)
    | .ret r o => 3 :: ret.pack (r, o)
    | .trap k o => 4 :: trap.pack (k, o)
    | .interrupt o => 5 :: origin.pack o) fun
    | 0 => arm target .jump
    | 1 => arm branch (fun (c, y, n, w) => .branch c y n w)
    | 2 => arm select (fun (r, t, cs, d) => .switch r t cs d)
    | 3 => arm ret (fun (r, o) => .ret r o)
    | 4 => arm trap (fun (k, o) => .trap k o)
    | 5 => arm origin .interrupt
    | _ => reject

/-- Block identities, debug fields and code. -/
structure Block where
  /-- Explicit block identifier. -/
  id : Id .block
  /-- Name from the compiler. -/
  label : String
  /-- Program order. -/
  insts : List Instruction
  /-- Final control transfer. -/
  term : Terminator
  /-- Source loop origin. -/
  loopOrigin : Option (Id .origin)
deriving Repr, DecidableEq

/-- Block serialization. -/
def block : Codec Block :=
  (idOf .block ⊗ text ⊗ instruction.vector ⊗ terminator ⊗ (idOf .origin).optional).record
    (fun (id, l, ins, t, origin) => ⟨id, l, ins, t, origin⟩)
    (fun b => (b.id, b.label, b.insts, b.term, b.loopOrigin))

/-- A signature records the slot and convention in addition to the type. -/
structure Param where
  /-- Parameter name. -/
  name : String
  /-- Local holding the incoming value. -/
  slot : Id .slot
  /-- Module type. -/
  ty : Id .type
  /-- Parameter convention. -/
  mode : Convention
deriving Repr, DecidableEq

/-- Ordered parameter fields. -/
def param : Codec Param :=
  (text ⊗ idOf .slot ⊗ idOf .type ⊗ convention).record
    (fun (n, s, t, m) => ⟨n, s, t, m⟩) (fun p => (p.name, p.slot, p.ty, p.mode))

/-- Slot purpose as declared by the wire. -/
inductive SlotKind where
  /-- Ordinary local. -/
  | localVar
  /-- Compiler-generated temporary. -/
  | temp
  /-- By-value argument. -/
  | paramValue
  /-- Consumed parameter. -/
  | paramSink
  /-- Shared parameter. -/
  | paramBorrow
  /-- Mutable parameter. -/
  | paramInout
deriving Repr, DecidableEq

/-- The six roles in declaration order. -/
def slotKind : Codec SlotKind :=
  enumeration [.localVar, .temp, .paramValue, .paramSink, .paramBorrow, .paramInout]

/-- The two supported formats differ in the middle of a slot record. -/
inductive Version where
  /-- Slot kind immediately followed by ownership. -/
  | v30
  /-- Optional presentation-local ordinal after the slot kind. -/
  | v31
deriving Repr, DecidableEq

/-- A local or temporary slot of one function. -/
structure Slot where
  /-- Ordinal within this function. -/
  id : Id .slot
  /-- Compiler name. -/
  name : String
  /-- Module type. -/
  ty : Id .type
  /-- Slot role. -/
  kind : SlotKind
  /-- No such field is encoded in v30. The v31 field can also be absent. -/
  presLocal : Option (Id .presLocal)
  /-- Role prior to any post-decoding normalization by Blood. -/
  ownership : SlotOwn
  /-- Flagged for conditional destruction. -/
  guarded : Bool
deriving Repr, DecidableEq

/-- Keep the original slot information so disagreement with the
parallel frame table can be rejected. -/
def slot (v : Version) : Codec Slot :=
  let localId : Codec (Option (Id .presLocal)) := match v with
    | .v30 => empty.record (fun _ => none) (fun _ => ())
    | .v31 => (idOf .presLocal).optional
  (idOf .slot ⊗ text ⊗ idOf .type ⊗ slotKind ⊗ localId ⊗ slotOwn ⊗ flag).record
    (fun (i, n, t, k, p, o, g) => ⟨i, n, t, k, p, o, g⟩)
    (fun s => (s.id, s.name, s.ty, s.kind, s.presLocal, s.ownership, s.guarded))

end Blood.Compiler.BIR.Wire
