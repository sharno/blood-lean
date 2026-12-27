import Blood.Prove.Numeric.Dispatch

namespace Blood.Prove.Numeric
open Surface (Expr Fields Args Arms)

/-- Append two independently typed frames in the order of their bindings. -/
def prepend {tail : Context} : {front : Context} →
    Frame front → Frame tail → Frame (front ++ tail)
  | [], _, ys => ys
  | (_, _) :: _, (a, xs), ys => (a, prepend xs ys)

/-- Constructor information used for checking exhaustiveness. Record
payloads do not influence the unguarded patterns of this fragment. -/
inductive Form where
  /-- A value whose payload is never examined in a pattern. -/
  | plain
  /-- The unsigned span constructor. -/
  | unsigned
  /-- The signed span constructor. -/
  | signed
  /-- A strict comparison. -/
  | strict
  /-- An inclusive comparison. -/
  | inclusive
  /-- Unsigned size of a nonnegative difference. -/
  | nonNeg
  /-- Unsigned magnitude of a negative difference. -/
  | neg
  /-- The most negative difference. -/
  | belowMin
  /-- A successful ordered tightening. -/
  | bounds
  /-- The affine expression fell below zero. -/
  | belowZero
  /-- The affine expression is in range. -/
  | inRange
  /-- The affine expression exceeded its limit. -/
  | aboveMax
  /-- An empty option. -/
  | absent
  /-- A present option. -/
  | present
  /-- A simultaneous match on two constructors. -/
  | pair (a b : Form)
  /-- No change from a relational constraint. -/
  | unchanged
  /-- A pair of optional tightened spans. -/
  | narrowed
  /-- Contradiction in a constraint. -/
  | conflict
deriving DecidableEq, Repr

/-- All shapes of values of the given type, independently of their payloads. -/
def forms : Kind → List Form
  | .tagged => [.unsigned, .signed]
  | .bound => [.strict, .inclusive]
  | .delta => [.nonNeg, .neg, .belowMin]
  | .ordered => [.conflict, .bounds]
  | .mulSub => [.belowZero, .inRange, .aboveMax]
  | .maybe _ => [.absent, .present]
  | .tightening => [.unchanged, .narrowed, .conflict]
  | .pair a b => (forms a).flatMap fun x => (forms b).map (.pair x)
  | .bool | .byte | .uint | .sint | .span | .comparison | .policy | .arithmetic | .division
  | .wide | .neResult | .verdict => [.plain]

/-- Erase data except for its constructor tags. -/
def form : (k : Kind) → k.Value → Form
  | .tagged, .unsigned .. => .unsigned
  | .tagged, .signed .. => .signed
  | .bound, .strict => .strict
  | .bound, .inclusive => .inclusive
  | .delta, .nonNeg _ => .nonNeg
  | .delta, .neg _ => .neg
  | .delta, .belowMin => .belowMin
  | .ordered, .conflict => .conflict
  | .ordered, .bounds .. => .bounds
  | .mulSub, .belowZero => .belowZero
  | .mulSub, .inRange _ => .inRange
  | .mulSub, .aboveMax => .aboveMax
  | .maybe _, none => .absent
  | .maybe _, some _ => .present
  | .tightening, .same => .unchanged
  | .tightening, .narrowed .. => .narrowed
  | .tightening, .conflict => .conflict
  | .pair a b, (l, r) => .pair (form a l) (form b r)
  | .bool, _ | .byte, _ | .uint, _ | .sint, _ | .span, _ | .comparison, _ | .policy, _
  | .arithmetic, _ | .division, _ | .wide, _ | .neResult, _ | .verdict, _ =>
    .plain

theorem form_mem (k : Kind) (x : k.Value) : form k x ∈ forms k := by
  induction k with
  | pair a b ha hb =>
    rcases x with ⟨l, r⟩
    exact List.mem_flatMap.mpr ⟨_, ha l, List.mem_map_of_mem (hb r)⟩
  | tagged | maybe | tightening | bound | delta | ordered | mulSub => cases x <;> simp [form, forms]
  | bool | byte | uint | sint | span | comparison | policy | arithmetic | division
  | wide | neResult | verdict => exact List.mem_cons_self ..

/-- A pattern binds values whose types depend on the successful arm.
The static shape test precisely predicts whether bindings can be produced. -/
structure Pattern (k : Kind) where
  /-- Names introduced before the outer scope. -/
  names : Context
  /-- Shape information used by the coverage check. -/
  covers : Form → Bool
  /-- Make the bindings if this alternative applies. -/
  extract : k.Value → Option (Frame names)
  /-- Matching a runtime value agrees with the static test. -/
  exactShape : ∀ v, (extract v).isSome = covers (form k v)

namespace Pattern

/-- A pattern without bindings, including wildcard and constructor tests. -/
def test (k : Kind) (p : Form → Bool) : Pattern k :=
  ⟨[], p, fun v => if p (form k v) then some () else none, by
    intro v; split <;> simp_all⟩

/-- Product patterns concatenate the two sets of local bindings. -/
def pair {a b : Kind} (l : Pattern a) (r : Pattern b) : Pattern (.pair a b) where
  names := l.names ++ r.names
  covers
    | .pair x y => l.covers x && r.covers y
    | _ => false
  extract p := do return prepend (← l.extract p.1) (← r.extract p.2)
  exactShape := by
    rintro ⟨x, y⟩
    simp only [form, ← l.exactShape, ← r.exactShape]
    cases l.extract x <;> cases r.extract y <;> rfl

end Pattern

end Blood.Prove.Numeric
