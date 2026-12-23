import Blood.Compiler.Infer.Bind.Source.Actions

namespace Blood.Compiler.Infer.Solver
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning prepend)
open Prove.Source.Typed.Control (Actions Runtime Output Stmt Fallible Transfer dropBindings)
open Occurs (State)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

/-- Scope of the public procedure. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("var", .var), ("ty", .ty)]
/-- Local identifiers share the lifetime of the enclosing body. -/
abbrev locals : Scope :=
  [("ti", .size), ("ri", .size), ("target", .ty), ("root", .var)] ++ args
/-- All failures use the same diagnostic type. -/
abbrev Block := Fallible actions .error

/-- A missing target must be rejected before reading the type node. -/
def missing : Block locals none :=
  .whenTrue (.two .ge (read "ti") (.one .len (.one .nodes (read "types")))) <|
  .bind "left" .explicit (.value (.choose (.two .lt (read "ri") (.one .len (.one .tys (read "inf"))))
    (.two .get (.one .tys (read "inf")) (read "ri")) (.one .ofIndex (.lit .zero)))) <|
  .raise (.call .mismatch (.cons (read "left") (.cons (read "target") .nil)))

/-- This branch leaves the caller even on a successful union. -/
def merge : Block locals none :=
  .whenLet (.two .get (.one .nodes (read "types")) (read "ti")) (.variable "other") <|
  .seq (.propagate .reason (.union dest (read "root") (read "other")))
    (.plain (.leave rfl))

/-- The occurrence test itself mutates the receiver. -/
def check : Block locals none :=
  .whenEffect (.occurs dest (read "types") (read "root") (read "target")) <|
    .raise (.call .cycle (.cons (read "root") (.cons (read "target") .nil)))

/-- Guard both columns before calling the trailed slot writer. -/
def write : Block locals none :=
  .leaveIf (.either
    (.two .ge (read "ri") (.one .len (.one .slots (read "inf"))))
    (.two .ge (read "ri") (.one .len (.one .ranks (read "inf"))))) <|
  .act (.setSlot dest (read "ri") (.call .bound (.cons (read "target") .nil)))

/-- Source order of the four distinct decision points. -/
def dispatch : Block locals none := .seq missing (.seq merge (.seq check write))

/-- Bind the two mutated lookup results and their physical indices. -/
def bindCode : Block args none :=
  .bind "root" .infer (.act (.find dest (read "var"))) <|
  .bind "target" .infer (.act (.resolve dest (read "types") (read "ty"))) <|
  .bind "ri" .infer (.value (.one .varIndex (read "root"))) <|
  .bind "ti" .infer (.value (.one .tyIndex (read "target"))) dispatch

/-- Only the first parameter is mutable. -/
def passing (name : String) : Prove.Source.Typed.Control.Passing :=
  if name = "inf" then .mutable else .value

end Blood.Compiler.Infer.Solver
