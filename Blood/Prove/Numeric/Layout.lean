import Blood.Surface.Calls
import Blood.Prove.Numeric.Match

namespace Blood.Prove.Numeric
open Surface (Expr Args Fields)

/-- A constructor signature enforces the declared field order and gives
each initializer the type of the corresponding slot. -/
structure Layout where
  /-- Declared field names and types. -/
  fields : Context
  /-- Type produced by this constructor. -/
  result : Kind
  /-- Assemble a record from exactly the typed fields. -/
  build : Frame fields → result.Value

private def endpoints (word : Kind) : Context :=
  [("bits", .byte), ("lo", word), ("hi", word)]

/-- Constructors in the verifier's span vocabulary. -/
def layout : Expr → Option Layout
  | .implicitTag "Bounds" =>
    some ⟨[("new_ha", .maybe .uint), ("new_lb", .maybe .uint)], .ordered,
      fun f => .bounds f.1 f.2.1⟩
  | .implicitTag "Unsigned" | .field (.var "Span") "Unsigned" =>
    some ⟨endpoints .uint, .tagged, fun f => .unsigned f.1 f.2.1 f.2.2.1⟩
  | .implicitTag "Signed" | .field (.var "Span") "Signed" =>
    some ⟨endpoints .sint, .tagged, fun f => .signed f.1 f.2.1 f.2.2.1⟩
  | .field (.var "NeResult") "Narrowed" =>
    some ⟨[("span", .tagged)], .neResult, fun f => .narrowed f.1⟩
  | .implicitTag "Narrowed" | .field (.var "TightenResult") "Narrowed" =>
    some ⟨[("a", .maybe .tagged), ("b", .maybe .tagged)], .tightening,
      fun f => .narrowed f.1 f.2.1⟩
  | _ => none

/-- A named record must supply all fields once and in order.
The pattern syntax for eliding trailing fields is never a value. -/
def initializers : Context → Fields → Option Args
  | [], .nil => some .nil
  | (key, _) :: more, .cons name expr tail =>
    if key = name then (initializers more tail).map (.cons expr) else none
  | [], .cons .. | _ :: _, .nil | _, .rest => none

theorem initializer_calls {params : Context} {fields : Fields} {args : Args}
    (ok : initializers params fields = some args) : args.calls = fields.calls := by
  induction params generalizing fields args with
  | nil =>
    cases fields <;> cases ok
    rfl
  | cons pair rest ih =>
    rcases pair with ⟨key, k⟩
    cases fields with
    | nil | rest => contradiction
    | cons name expr tail =>
      rw [initializers] at ok
      split at ok
      · obtain ⟨inner, h, rfl⟩ := Option.map_eq_some_iff.mp ok
        rw [Args.calls, Fields.calls, ih h]
      · contradiction

/-- Constant constructors that do not require a payload. -/
def variant {Γ : Context} : String → String → Option (Term Γ)
  | "CmpOp", name => cmpLiteral name
  | "NeResult", "Same" => some (literal .neResult .same)
  | "NeResult", "Conflict" => some (literal .neResult .conflict)
  | "TightenResult", "Same" => some (literal .tightening .same)
  | "TightenResult", "Conflict" => some (literal .tightening .conflict)
  | "WrapVerdict", "Holds" => some (literal .verdict .holds)
  | "WrapVerdict", "Breaks" => some (literal .verdict .breaks)
  | "WrapVerdict", "Unshown" => some (literal .verdict .unshown)
  | _, _ => none

/-- A short constructor must belong to the type expected at this site. -/
def implicitValue {Γ : Context} : Option Kind → String → Option (Term Γ)
  | some (.maybe k), "None" => some (literal (.maybe k) none)
  | some .delta, "BelowMin" => some (literal .delta .belowMin)
  | some .mulSub, "BelowZero" => some (literal .mulSub .belowZero)
  | some .mulSub, "AboveMax" => some (literal .mulSub .aboveMax)
  | some .ordered, "Conflict" => some (literal .ordered .conflict)
  | some .tightening, "Conflict" => some (literal .tightening .conflict)
  | some .tightening, "Same" => some (literal .tightening .same)
  | _, _ => none

end Blood.Prove.Numeric
