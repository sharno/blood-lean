import Blood.Prove.Numeric.Primitives

namespace Blood.Prove.Numeric
open Surface (Expr Arms)
open Interval

private def tag (type name : String) : Expr := .field (.var type) name

private def comparison : Comparison → Expr
  | .lt => tag "CmpOp" "Lt"
  | .le => tag "CmpOp" "Le"
  | .gt => tag "CmpOp" "Gt"
  | .ge => tag "CmpOp" "Ge"
  | .eq => tag "CmpOp" "Eq"
  | .ne => tag "CmpOp" "Ne"

private def arithmetic : Arith → Expr
  | .add => tag "UnsignedArithOp" "Add"
  | .sub => tag "UnsignedArithOp" "Sub"
  | .mul => tag "UnsignedArithOp" "Mul"

private def policy : Policy → Expr
  | .strict => tag "UnsignedArithPolicy" "CheckedStrict"
  | .saturating => tag "UnsignedArithPolicy" "Saturating"

private def division : Division → Expr
  | .div => tag "UnsignedDivOp" "Div"
  | .rem => tag "UnsignedDivOp" "Rem"

private def bound : Witness.Bound → Expr
  | .strict => tag "BoundKind" "Strict"
  | .inclusive => tag "BoundKind" "Inclusive"

/-- All values of a finite pattern domain and their source patterns. -/
structure Tags (k : Kind) where
  /-- Scrutinee converted to a key for lookup. -/
  key : k.Value → Expr
  /-- Enumeration of the finite domain. -/
  values : List k.Value
  /-- Every possible scrutinee participates in coverage checking. -/
  complete : ∀ v, v ∈ values

/-- The domains supported by the source match checker. -/
def tags : (k : Kind) → Option (Tags k)
  | .comparison => some ⟨comparison, [.lt, .le, .gt, .ge, .eq, .ne], by
      intro op; cases op <;> simp⟩
  | .arithmetic => some ⟨arithmetic, [.add, .sub, .mul], by intro op; cases op <;> simp⟩
  | .division => some ⟨division, [.div, .rem], by intro op; cases op <;> simp⟩
  | .policy => some ⟨policy, [.strict, .saturating], by intro p; cases p <;> simp⟩
  | .bound => some ⟨bound, [.strict, .inclusive], by intro b; cases b <;> simp⟩
  | .pair l r => do
    let left ← tags l
    let right ← tags r
    let pairs := left.values.flatMap fun a => right.values.map (a, ·)
    return ⟨fun (a, b) => .pair (left.key a) (right.key b), pairs, by
      rintro ⟨a, b⟩
      exact List.mem_flatMap.mpr ⟨a, left.complete a, List.mem_map_of_mem (right.complete b)⟩⟩
  | .bool | .sint | .byte | .uint | .span | .tagged | .neResult
  | .tightening | .verdict | .delta | .ordered | .wide | .mulSub | .maybe _ => none

/-- The only variant constants returned directly by the selected bodies. -/
def cmpLiteral {Γ : Context} (name : String) : Option (Term Γ) := do
  let ts ← tags .comparison
  let op ← ts.values.find? (fun v => decide (ts.key v = tag "CmpOp" name))
  return literal .comparison op

/-- A dispatch table is indexed by the expected result type. -/
abbrev Table (Γ : Context) (r : Kind) := List (Expr × Code Γ r)

/-- Every valid key occurs exactly once and no other patterns occur. -/
def covers {Γ : Context} {k r : Kind} (ts : Tags k) (rows : Table Γ r) : Prop :=
  (rows.map Prod.fst).Nodup ∧ (rows.map Prod.fst).Perm (ts.values.map ts.key)

instance {Γ : Context} {k r : Kind} (ts : Tags k) (rows : Table Γ r) :
    Decidable (covers ts rows) := by unfold covers; infer_instance

/-- A table accepted for this domain has a branch for every input.
The domain operations are independent of branch evaluation. -/
theorem covered {Γ : Context} {k r : Kind} {ts : Tags k} {rows : Table Γ r}
    (ok : covers ts rows) (input : k.Value) :
    ∃ entry, rows.lookup (ts.key input) = some entry := by
  have found := (ok.2.mem_iff).mpr (List.mem_map_of_mem (f := ts.key) (ts.complete input))
  clear ok
  induction rows with
  | nil => contradiction
  | cons row rest ih =>
    rcases row with ⟨key, code⟩
    by_cases h : ts.key input = key
    · exact ⟨code, by simp [h]⟩
    · simp only [List.map_cons, List.mem_cons, h, false_or] at found
      simpa only [List.lookup_cons, beq_eq_false_iff_ne.mpr h] using ih found

/-- Exhaustive pattern selection. Only the chosen branch is run. -/
def dispatch {Γ : Context} {r : Kind} (scrutinee : Term Γ) (rows : Table Γ r) :
    Option (Term Γ) := do
  let ts ← tags scrutinee.type
  guard (decide (covers ts rows))
  return ⟨r, fun frame => do
    let key := ts.key (← scrutinee.run frame)
    let branch ← rows.lookup key
    branch frame⟩

end Blood.Prove.Numeric
