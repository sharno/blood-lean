import Blood.Compiler.Own.Vacancies.Model
import Blood.Compiler.Own.Export
import Blood.Compiler.Types.Integer

namespace Blood.Compiler.Own.Numbers
open Vacancies (ValueId)
open Types (Format)

/-- Only integer widths and signs are consulted for propagating names. -/
inductive Node where
  /-- Actual signedness and width from the type table. -/
  | integer (format : Format)
  /-- A distinct node ordinal still participates in literal interning. -/
  | other
deriving DecidableEq

/-- A write inside a cycle disqualifies the whole local, including
writes to a projection. -/
inductive Frequency where
  /-- The block is acyclic. -/
  | once
  /-- The block lies on a cycle. -/
  | repeated
deriving DecidableEq

/-- The complete operation column relevant to value numbering. -/
inductive Op where
  /-- A place is read into a temporary. -/
  | read (dst place : Nat)
  /-- A temporary is written into a place. -/
  | fill (place src : Nat) (frequency : Frequency)
  /-- A local starts as a view. -/
  | bind (localId : Nat)
  /-- A literal has the given bit pattern and the type of its destination. -/
  | literal (dst bits : Nat)
  /-- An integer cast with exactly one temporary argument. -/
  | cast (dst src : Nat)
  /-- A value produced by an unmodeled operation. -/
  | unknown (dst : Nat)
  /-- No assignment or index identity effect. -/
  | skip
deriving DecidableEq

/-- Inputs to the flat demand and propagation sweeps. The CFG bindings
and observed temporary names come from the corresponding flow snapshot. -/
structure Input where
  /-- Integer projection of the type table. -/
  types : List Node
  /-- Number of parameters, at the beginning of the local table. -/
  params : Nat
  /-- Local type ids. -/
  locals : List Nat
  /-- Temporary type ids. -/
  temps : List Nat
  /-- Places with a mutable use anywhere in the graph. -/
  mutations : List Nat
  /-- Block parameters, whose values are supplied by predecessor edges. -/
  phis : List Nat
  /-- Every operation in ordinal order. -/
  ops : List Op
  /-- Observed stable local names after solving. -/
  observed : List (Option ValueId)
deriving DecidableEq

/-- Combine the separate projection with the original place table. -/
structure Context where
  /-- Data from the mode pass. -/
  input : Input
  /-- Same places as in flow_path. -/
  places : List Binding
deriving DecidableEq

/-- Temporary and local coordinates are disjoint. -/
inductive Reg where
  /-- Source-level or synthetic local. -/
  | local (i : Nat)
  /-- CFG temporary. -/
  | temp (i : Nat)
deriving DecidableEq

namespace Context

variable (g : Context)

/-- Original primitive integer format, if any. -/
def format (r : Reg) : Option Format := do
  let i ← match r with
    | .local j => g.input.locals[j]?
    | .temp j => g.input.temps[j]?
  let .integer f ← g.input.types[i]? | none
  return f

/-- Reference to any part of a local variable. -/
def localRoot (p : Nat) : Option Nat := do
  let b ← g.places[p]?
  let .local i := b.place.root | none
  return i

/-- A whole-place assignment or read can carry the value of the root. -/
def whole (p : Nat) : Option Reg := do
  let b ← g.places[p]?
  guard (b.place.steps.isEmpty)
  match b.place.root with
  | .local i => some (.local i)
  | .temp i => some (.temp i)
  | .arena _ => none

/-- Assigning a subfield never assigns a name to the entire variable. -/
def direct (p : Nat) : Option Nat := do
  let .local i ← g.whole p | none
  return i

end Context
end Blood.Compiler.Own.Numbers
