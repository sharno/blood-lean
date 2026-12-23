import Blood.Compiler.Own.Numbers.Model

namespace Blood.Compiler.Own.Numbers
open Types (Format)

/-- An expression depends solely on input parameters. -/
inductive Formula where
  /-- A parameter, interpreted in its declared integer format. -/
  | param (i : Nat) (type : Format)
  /-- Low bits of a typed constant. -/
  | literal (bits : Nat) (type : Format)
  /-- Truncate or reinterpret a previous value. -/
  | cast (dst : Format) (arg : Formula)
deriving DecidableEq

/-- Values supplied at entry, before coercion to their declared formats. -/
abbrev Inputs := Nat → Int

namespace Formula

/-- A range bound on the expression's result. It can be tighter than the
declared type of a register holding this expression after a widening. -/
def format : Formula → Format
  | .param _ f | .literal _ f | .cast f _ => f

/-- All conversions use the destination's two's-complement interval. -/
def eval (args : Inputs) : Formula → Int
  | .param i f => f.cast (args i)
  | .literal n f => f.cast n
  | .cast f x => f.cast (eval args x)

theorem range (args : Inputs) (x : Formula) : x.format.holds (x.eval args) := by
  cases x <;> exact Format.cast_holds ..

/-- Erase a cast only on a successful inclusion check on nonempty widths. -/
def convert (dst : Format) (x : Formula) : Formula :=
  if 0 < x.format.bits ∧ 0 < dst.bits ∧ x.format.widening dst = true then x else .cast dst x

theorem convert_exact (args : Inputs) (dst : Format) (x : Formula) :
    (convert dst x).eval args = dst.cast (x.eval args) := by
  rw [convert]
  split
  · rename_i h
    exact ((Format.preserves_iff h.1 h.2.1).mp h.2.2 _ (range ..)).symm
  · rfl

end Formula

/-- Primitive updates to the integer projection, before any optimization.
The general case can produce a different value every time it executes. -/
inductive Source where
  /-- Parameter initialization. -/
  | param (i : Nat) (type : Format)
  /-- Integer literal. -/
  | literal (bits : Nat) (type : Format)
  /-- Whole-register copy. -/
  | copy (src : Reg)
  /-- Conversion to the destination register's format. -/
  | cast (dst : Format) (src : Reg)
  /-- Unmodeled producer, a possible mutation, or a block parameter. -/
  | unknown
deriving DecidableEq

/-- Exactly one destination per primitive update. -/
structure Write where
  /-- A local or a temporary. -/
  dst : Reg
  /-- What supplies its new value. -/
  source : Source
deriving DecidableEq

/-- Partial symbolic knowledge. A missing entry leaves the register unrestricted. -/
abbrev Symbols := List (Reg × Formula)

/-- Read a symbolically computed operand. -/
def Source.symbolic (s : Symbols) : Source → Option Formula
  | .param i f => some (.param i f)
  | .literal n f => some (.literal n f)
  | .copy r => s.lookup r
  | .cast f r => Formula.convert f <$> s.lookup r
  | .unknown => none

/-- A concrete state may contain arbitrary other integers. -/
abbrev Registers := Reg → Option Int

/-- Unoptimized concrete operation. Missing operands stop execution.
An unknown producer may return any value supplied by the environment. -/
def Source.read (args : Inputs) (s : Registers) (arbitraryValue : Int) : Source → Option Int
  | .param i f => some (f.cast (args i))
  | .literal n f => some (f.cast n)
  | .copy r => s r
  | .cast f r => f.cast <$> s r
  | .unknown => some arbitraryValue

/-- Claims about defined values. Reads must separately prove that the
register has been defined on the execution in question. -/
def Agrees (args : Inputs) (syms : Symbols) (s : Registers) : Prop :=
  ∀ r x v, syms.lookup r = some x → s r = some v → x.eval args = v

theorem Source.sound {syms : Symbols} {s : Registers} {args : Inputs}
    {src : Source} {x : Formula} {v untracked : Int} (ok : Agrees args syms s)
    (known : src.symbolic syms = some x) (eval : src.read args s untracked = some v) :
    x.eval args = v := by
  cases src with
  | param | literal =>
    simp only [symbolic, read, Option.some.injEq] at known eval
    subst x v
    rfl
  | copy r => exact ok r x v known eval
  | cast f r =>
    simp only [symbolic, read, Option.map_eq_map, Option.map_eq_some_iff] at known eval
    obtain ⟨arg, ha, rfl⟩ := known
    obtain ⟨value, hv, rfl⟩ := eval
    rw [Formula.convert_exact, ok r arg value ha hv]
  | unknown => contradiction

end Blood.Compiler.Own.Numbers
