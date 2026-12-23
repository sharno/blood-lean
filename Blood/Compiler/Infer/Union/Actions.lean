import Blood.Compiler.Infer.Union.Meaning
import Blood.Compiler.Infer.Union.Write

namespace Blood.Compiler.Infer.Rule
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Actions Runtime Output)

/-- The three helper routines imported by union_vars. -/
structure Library where
  /-- Find the representative, possibly compressing paths. -/
  find : Table → Var → Option (Var × Table)
  /-- Merge the two literal kinds. -/
  join : Join
  /-- Redirect a child, logging the old row when required. -/
  setSlot : Table → Nat → Slot → Option Table

/-- Each import has a separately proved implementation. -/
structure Implements (lib : Library) : Prop where
  /-- Lookup is total even on malformed inputs. -/
  find : ∀ t v, lib.find t v = some (t.find v)
  /-- A literal mismatch is a successful call returning an empty option. -/
  join : ∀ p c, lib.join p c = some (p.join c)
  /-- A write requires a valid row and, under a mark, one free undo entry. -/
  setSlot : ∀ {t : Table} {i : Nat} {old : Cell}, t.rows.read i = some old →
    ∀ s, (t.marks ≠ [] → t.undo.length + 1 < 2^64) → lib.setSlot t i s = t.setSlot i s

/-- The input parameter is mutable and remains in scope across matches. -/
abbrev Dest (Γ : Scope) := Ref "inf" Kind.arena Γ

/-- Primitive writes and imported mutations. -/
inductive Write : Scope → Option Kind → Type where
  /-- A lookup can change the parent forest. -/
  | find {Γ} (dst : Dest Γ) (v : Term Γ .var) : Write Γ (some .var)
  /-- Save the old winning row, once for both updates. -/
  | save {Γ} (dst : Dest Γ) (e : Term Γ .undo) : Write Γ none
  /-- Write the new label. -/
  | slot {Γ} (dst : Dest Γ) (i : Term Γ .size) (s : Term Γ .slot) : Write Γ none
  /-- Checked byte addition at a physical rank index. -/
  | addRank {Γ} (dst : Dest Γ) (i : Term Γ .size) (n : Term Γ .rank) : Write Γ none
  /-- Delegate a complete trailed write. -/
  | setSlot {Γ} (dst : Dest Γ) (i : Term Γ .size) (s : Term Γ .slot) : Write Γ none

/-- Only the payload of an actual option can be unwrapped. -/
inductive Optional : Kind → Kind → Type where
  /-- The result type fixes the effective binding type. -/
  | some {k} : Optional (.opt k) k

/-- Preserve the spelling of each side effect. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := Optional
  Op := Write
  erase := fun
    | .find _ v => .call (.field (.var "InferTable") "find")
        (.cons (.byMut (.var "inf")) (.cons v.erase .nil))
    | .save _ e => .call (.field (.field (.var "inf") "undo") "push") (.cons e.erase .nil)
    | .slot _ i s => .store (.index (.field (.var "inf") "slots") i.erase) s.erase
    | .addRank _ i n => .update .add (.index (.field (.var "inf") "ranks") i.erase) n.erase
    | .setSlot _ i s => .call (.var "infer_set_slot")
        (.cons (.byMut (.var "inf")) (.cons i.erase (.cons s.erase .nil)))

/-- Operating on the newest-first undo stack makes a Blood push a cons.
Every store checks its physical index. A rank increment also checks its
mathematical sum before converting to a byte. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Write Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | _, _, .find dst v, env => do
    let a := dst.get env
    let (r, t) ← lib.find a.table (← v.eval (meaning lib.join) env)
    return (r, dst.set { a with table := t } env)
  | _, _, .save dst e, env => do
    let a := dst.get env
    let saved ← e.eval (meaning lib.join) env
    if a.table.undo.length + 1 < 2^64 then
      return ((), dst.set { a with table.undo := saved :: a.table.undo } env)
    else none
  | _, _, .slot dst i s, env => do
    let a := dst.get env
    let index ← i.eval (meaning lib.join) env
    let next ← s.eval (meaning lib.join) env
    let slots := a.table.rows.slots
    if index < slots.length then
      return ((), dst.set { a with table.rows.slots := slots.set index next } env)
    else none
  | _, _, .addRank dst i n, env => do
    let a := dst.get env
    let index ← i.eval (meaning lib.join) env
    let ranks := a.table.rows.ranks
    let old ← ranks[index]?
    let delta ← n.eval (meaning lib.join) env
    if old.toNat + delta.toNat < 2^8 then
      return ((), dst.set { a with table.rows.ranks := ranks.set index (old + delta) } env)
    else none
  | _, _, .setSlot dst i s, env => do
    let a := dst.get env
    let t ← lib.setSlot a.table (← i.eval (meaning lib.join) env) (← s.eval (meaning lib.join) env)
    return ((), dst.set { a with table := t } env)

/-- Link the three helpers and the typed fallible interpreter. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning lib.join
  items := Empty.elim
  payload := fun | .some, x => x
  act := act lib

end Blood.Compiler.Infer.Rule
