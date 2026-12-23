import Blood.Prove.Numeric.Pattern

namespace Blood.Prove.Numeric.Pattern
open Surface (Expr Fields)

/-- Product projections used only after a constructor has matched. Wildcard
fields leave no binding and consume no slot in a branch's environment. -/
private structure Bindings (α : Type) where
  names : Context
  take : α → Frame names

private def slot (k : Kind) (name : String) : Bindings k.Value :=
  if name = "_" then ⟨[], fun _ => ()⟩ else ⟨[(name, k)], fun v => (v, ())⟩

private def combine {α β : Type} (a : Bindings α) (b : Bindings β) : Bindings (α × β) :=
  ⟨a.names ++ b.names, fun p => prepend (a.take p.1) (b.take p.2)⟩

private def triple (k : Kind) (w lo hi : String) : Bindings (UInt8 × k.Value × k.Value) :=
  combine (slot .byte w) (combine (slot k lo) (slot k hi))

private def unsigned (w x y : String) : Pattern .tagged :=
  let b := triple .uint w x y
  ⟨b.names, (· == .unsigned), fun s => match s with
     | .unsigned width lo hi => some (b.take (width, lo, hi))
     | .signed .. | .float32 .. | .float64 .. => none, by intro s; cases s <;> rfl⟩

private def signed (w x y : String) : Pattern .tagged :=
  let b := triple .sint w x y
  ⟨b.names, (· == .signed), fun s => match s with
     | .signed width lo hi => some (b.take (width, lo, hi))
     | .unsigned .. | .float32 .. | .float64 .. => none, by intro s; cases s <;> rfl⟩

private def present (k : Kind) (name : String) : Pattern (.maybe k) :=
  let b := slot k name
  ⟨b.names, (· == .present), fun v => v.map b.take, by intro v; cases v <;> rfl⟩

private def narrowed (a b : String) : Pattern .tightening :=
  let slots := combine (slot (.maybe .tagged) a) (slot (.maybe .tagged) b)
  ⟨slots.names, (· == .narrowed), fun result => match result with
     | .narrowed x y => some (slots.take (x, y))
     | .same | .conflict => none, by intro r; cases r <;> rfl⟩

private def components : Fields → Option (String × String × String)
  | .cons "bits" (.var w) (.cons "lo" (.var x) (.cons "hi" (.var y) .nil)) => some (w, x, y)
  | .cons "bits" (.var w) .rest => some (w, "_", "_")
  | .rest => some ("_", "_", "_")
  | _ => none

/-- Recognize constructor tests and their alternatives. A tag test
does not implicitly bind or copy any of the payload fields. -/
def selector (k : Kind) : Expr → Option (Form → Bool)
  | .var "_" => some fun _ => true
  | .binary .bitOr a b => do
    let left ← selector k a
    let right ← selector k b
    return fun shape => left shape || right shape
  | .field (.var "Span") name => do
    let .tagged := k | none
    let shape ← match name with
      | "Unsigned" => some Form.unsigned
      | "Signed" => some Form.signed
      | "Float32" => some Form.float32
      | "Float64" => some Form.float64
      | _ => none
    return (· == shape)
  | .implicitTag name | .field (.var "Option") name => do
    let .maybe _ := k | none
    match name with
    | "Some" => some (· == .present)
    | "None" => some (· == .absent)
    | _ => none
  | _ => none

/-- Elaborate a pattern against its scrutinee type. Alternatives with
different local bindings cannot share a body. -/
private def decode : (k : Kind) → Expr → Option (Pattern k)
  | .pair a b, .pair x y => do return pair (← decode a x) (← decode b y)
  | .tagged, .record (.field (.var "Span") name) fields => do
    let (w, x, y) ← components fields
    match name with
    | "Unsigned" => some (unsigned w x y)
    | "Signed" => some (signed w x y)
    | _ => none
  | .maybe k, .call (.implicitTag "Some") (.cons (.var name) .nil) => some (present k name)
  | .maybe k, .call (.field (.var "Option") "Some") (.cons (.var name) .nil) =>
    some (present k name)
  | .tightening, .record (.field (.var "TightenResult") "Narrowed")
      (.cons "a" (.var x) (.cons "b" (.var y) .nil)) => some (narrowed x y)
  | k, .var "_" => some (test k fun _ => true)
  | k, .var name => some ⟨[(name, k)], fun _ => true, fun v => some (v, ()), fun _ => rfl⟩
  | k, e => (selector k e).map (test k)

/-- Repeated names within a pattern are not fresh bindings. -/
def read (k : Kind) (e : Expr) : Option (Pattern k) := do
  let pattern ← decode k e
  guard (decide (pattern.names.map Prod.fst).Nodup)
  return pattern

end Blood.Prove.Numeric.Pattern
