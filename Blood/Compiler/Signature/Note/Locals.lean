import Blood.Compiler.Signature.Note.Regions

namespace Blood.Compiler.Signature.Note
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Signature.Vector (Env Proc Slot slot runtime Imports Sorter actions Supply mutate
  appendOne exchange vacant exchange_boundary read_boundary)
open Prove.Source.Typed.Control (unbind thenDo forRange resume)

/-- Entry arguments, unchanged except for the path vector. -/
abbrev inputs (m : Mode) (p : ParamPath) (ps : List ParamPath) : Env Code.request :=
  (ps, p, Code.throughFlag m, ())

/-- The fixed position and the vector it indexes. -/
abbrev atPosition (m : Mode) (p : ParamPath) (pos : Nat) (ps : List ParamPath) : Env located :=
  (pos, inputs m p ps)

/-- The scanning cursor may still be inside the block. -/
abbrev finding (d : Regions) (m : Mode) (p : ParamPath) (i : Nat) (ps : List ParamPath) :
    Env searching := (i, d.size, atPosition m p d.front.length ps)

/-- Counter value while scanning the covered range. -/
abbrev counting (d : Regions) (m : Mode) (p : ParamPath) (removed : Nat) (ps : List ParamPath) :
    Env measured := (removed, finding d m p d.stop ps)

/-- Pack the current buffer with the current vector. -/
abbrev buffer (d : Regions) (m : Mode) (p : ParamPath) (saved ps : List ParamPath) :
    Env collected := (saved, counting d m p (d.removed m p) ps)

/-- The new first position for the unmodified tail. -/
def destination (d : Regions) (m : Mode) (p : ParamPath) :=
  d.front.length + 1 + (d.retained m p).length

/-- All top-level locals in the shift stage. -/
abbrev moving (d : Regions) (m : Mode) (p : ParamPath) (saved ps : List ParamPath) :
    Env shifted := (destination d m p, buffer d m p saved ps)

/-- The old value at the insertion index is bound but not used again. -/
abbrev restoring (d : Regions) (m : Mode) (p old : ParamPath) (saved ps : List ParamPath) :
    Env replaced := (some old, moving d m p saved ps)

/-- A range iteration with its loop-local index discarded. -/
def runIndex {Γ : Scope} (eq : Equality) (lib : Calls) (sorter : Sorter) (imports : Imports)
    (fuel : Nat) (body : Statement (iter Γ)) (j : Nat) (env : Env Γ) : Outcome (Env Γ) Unit :=
  unbind (body.run (runtime eq lib sorter imports) fuel (j, env))

/-- With at least one deletion there is room to write p itself plus
all retained paths without overwriting the old tail. -/
theorem destination_le {d : Regions} {m : Mode} {p : ParamPath} (someRemoved : 0 < d.removed m p) :
    destination d m p ≤ d.stop := by
  have bound := d.partition m p
  unfold destination Regions.stop
  omega

/-- Alongside arbitrary arguments to a procedure, this bound ensures
that even the intermediate n+1 in the final truncation fits. -/
def Fits (d : Regions) := d.size + 1 < 2^64

end Blood.Compiler.Signature.Note
