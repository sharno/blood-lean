import Blood.Compiler.Own.Vacancies.Program.Types

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed.Control (Actions Routine Runtime Stmt)
open Surface (Expr)

/-- Receiver and one argument. -/
def method (recv : Expr) (name : String) (arg : Expr) : Expr :=
  .call (.field recv name) (.cons arg .nil)

/-- Member and collection operations on actual projected columns. -/
def Unary.erase {a b : Kind} : Unary a b → Expr → Expr
  | .neg, x => .unary .not x
  | .path, x | .cfgPath, x => .field x "path"
  | .loan, x => .field x "guard_loan"
  | .op, x => .field x "take_op"
  | .indices, x => .field x "at"
  | .maybe, x => .field x "maybe"
  | .clone, x | .copy, x => .call (.field x "clone") .nil
  | .count, x | .length, x => .call (.field x "len") .nil
  | .places, x => .field (.field x "places") "rows"
  | .placeIndex, x | .tempIndex, x | .pathIndex, x =>
    method (.field (.var "blood") "Ordinal") "index" x
  | .steps, x => .field x "steps"
  | .mapping, x => .field (.field x "tree") "cfg_to_own"
  | .temps, x => .field x "temp_val_id"
  | .current, x => .field x "vacancies"
  | .blocks, x => .field x "block_vacancies"

/-- The only imported calls are the other checked helpers. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := Call
  Pattern := Pattern
  Collection := Collection
  name := fun
    | .same => "flow_vacancy_same"
    | .slot => "flow_vacancy_slot"
    | .path => "flow_path"
    | .indices => "flow_indices"
    | .make => "Vacancy"
  recordHead := fun
    | .make => some (.var "Vacancy")
    | .same | .slot | .path | .indices => none
  constant := fun
    | .zero => .number "0"
    | .flag b => .var (if b then "true" else "false")
    | .values | .rows => .vector .nil
  unary := Unary.erase
  binary := fun
    | .eq _, x, y => .binary .eq x y
    | .gt, x, y => .binary .gt x y
    | .viewPlace, x, y => method x "place_view" y
    | .place, x, y | .path, x, y | .index, x, y | .block, x, y | .witness, x, y => .index x y
  pattern := fun
    | .element =>
      .record (.field (.field (.field (.var "blood") "cfg") "Step") "Element")
        (.cons "at" (.var "at") .nil)

/-- Scoped, typed expression. -/
abbrev Term := Prove.Source.Typed.Term language

/-- The only vector mutations and record writes in the two loops. -/
inductive Write : Scope → Option Kind → Type where
  /-- Append one index into a fresh vector. -/
  | pushValue {Γ n} (dst : Ref n Kind.values Γ) (x : Term Γ .value) : Write Γ none
  /-- Append one retained witness. -/
  | pushRow {Γ n} (dst : Ref n Kind.rows Γ) (x : Term Γ .row) : Write Γ none
  /-- Move a list into the cursor. -/
  | replace {Γ} (dst : Ref "cur" Kind.cursor Γ) (xs : Term Γ .rows) : Write Γ none
  /-- Append at the selected block. -/
  | append {Γ} (dst : Ref "slabs" Kind.slabs Γ) (b : Term Γ .size) (x : Term Γ .row) :
      Write Γ none
  /-- Change one existing flag. -/
  | mark {Γ} (dst : Ref "slabs" Kind.slabs Γ) (b i : Term Γ .size) (v : Term Γ .bool) :
      Write Γ none

/-- Keep the exact lvalue for a block. -/
def atBlock (index : Expr) : Expr :=
  .index (.field (.var "slabs") "block_vacancies") index

/-- Changes are visible even across a continue or break. -/
abbrev actions : Actions language where
  Element := fun a b => Collection b a
  Optional := fun _ _ => Empty
  Op := Write
  erase := fun
    | @Write.pushValue _ n _ x | @Write.pushRow _ n _ x => method (.var n) "push" x.erase
    | .replace _ xs => .store (.field (.var "cur") "vacancies") xs.erase
    | .append _ b x => method (atBlock b.erase) "push" x.erase
    | .mark _ b i v =>
      .store (.field (.index (atBlock b.erase) i.erase) "maybe") v.erase

/-- All declarations produce a result. -/
abbrev Query (Γ : Scope) (k : Kind) := Routine actions Γ (some k)

/-- The join and refill declarations both return a Boolean. -/
abbrev Body (Γ : Scope) := Stmt actions (some .bool) Γ

/-- Resolve locals in the precise lexical scope. -/
def ref {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (resolve name k Γ).get ok

/-- Read the local given the same lookup proof as an assignment. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k := .var (ref name ok)

end Blood.Compiler.Own.Vacancies.Program
