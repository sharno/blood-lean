import Blood.Compiler.BIR.Wire.Schema

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Bounds-check mode from the instruction itself. -/
inductive Bounds where
  /-- A dynamic bounds check. -/
  | checked
  /-- A proof is needed to omit the check. -/
  | proved
  /-- A range bound accompanies the index. -/
  | indexMax (maximum : Word)
deriving Repr, DecidableEq

/-- Never interpret an omitted bounds check as a checked access. -/
def bounds : Codec Bounds :=
  tagged (fun
    | .checked => [0]
    | .proved => [1]
    | .indexMax maximum => 2 :: word.pack maximum) fun
    | 0 => constant .checked
    | 1 => constant .proved
    | 2 => arm word .indexMax
    | _ => reject

/-- An address projection retains the element or field type. -/
inductive Projection where
  /-- A field of a particular alternative. -/
  | variant (choice : Fin (2^32)) (field : Word) (ty : Id .type)
  /-- A record field. -/
  | field (offset : Word) (ty : Id .type)
  /-- Dynamic subscript using a register. -/
  | index (reg : Id .reg) (elem : Id .type) (mode : Bounds)
  /-- Indirection. -/
  | deref (elem : Id .type) (writable : Bool)
  /-- One of the possibly overlapping fields of a union. -/
  | unionField (offset : Word) (ty : Id .type)
deriving Repr, DecidableEq

/-- All five v30 projection tags. -/
def projection : Codec Projection :=
  let field := word ⊗ idOf .type
  let index := idOf .reg ⊗ idOf .type ⊗ bounds
  let deref := idOf .type ⊗ flag
  tagged (fun
    | .variant c i ty => 0 :: (small ⊗ field).pack (c, i, ty)
    | .field i ty => 1 :: field.pack (i, ty)
    | .index r ty m => 2 :: index.pack (r, ty, m)
    | .deref ty mutable => 3 :: deref.pack (ty, mutable)
    | .unionField i ty => 4 :: field.pack (i, ty)) fun
    | 0 => arm (small ⊗ field) (fun (c, i, ty) => .variant c i ty)
    | 1 => arm field (fun (i, ty) => .field i ty)
    | 2 => arm index (fun (r, ty, m) => .index r ty m)
    | 3 => arm deref (fun (ty, mutable) => .deref ty mutable)
    | 4 => arm field (fun (i, ty) => .unionField i ty)
    | _ => reject

/-- A physical slot and a typed path through it. -/
structure Place where
  /-- Slot ordinal. -/
  root : Id .slot
  /-- Projections in evaluation order. -/
  steps : List Projection
deriving Repr, DecidableEq

/-- Positional place encoding. -/
def place : Codec Place :=
  (idOf .slot ⊗ projection.vector).record (fun (s, p) => ⟨s, p⟩) (fun p => (p.root, p.steps))

/-- Two ways of accessing memory in ownership instructions. -/
inductive Access where
  /-- Direct slot access. -/
  | root (whereAt : Place)
  /-- Through the loan held at the given place. -/
  | through (whereAt : Place) (loan : Id .loan) (path : List Projection)
deriving Repr, DecidableEq

/-- The loan ordinal is mandatory for indirect accesses. -/
def access : Codec Access :=
  let through := place ⊗ idOf .loan ⊗ projection.vector
  tagged (fun
    | .root p => 0 :: place.pack p
    | .through p loan path => 1 :: through.pack (p, loan, path)) fun
    | 0 => arm place .root
    | 1 => arm through (fun (p, l, steps) => .through p l steps)
    | _ => reject

/-- Use of a computed register as an ownership operand. -/
inductive Use where
  /-- Read a plain or borrowed value. -/
  | inspect (reg : Id .reg)
  /-- Deliver an owned value. -/
  | consume (reg : Id .reg)
  /-- Acquire a new reference. -/
  | acquire (reg : Id .reg)
deriving Repr, DecidableEq

/-- Underlying register before accounting for the mode. -/
def Use.reg : Use → Id .reg
  | .inspect r | .consume r | .acquire r => r

/-- Encode the mode separately from its register. -/
def use : Codec Use :=
  let reg := idOf .reg
  tagged (fun
    | .inspect r => 0 :: reg.pack r
    | .consume r => 1 :: reg.pack r
    | .acquire r => 2 :: reg.pack r) fun
    | 0 => arm reg .inspect
    | 1 => arm reg .consume
    | 2 => arm reg .acquire
    | _ => reject

end Blood.Compiler.BIR.Wire
