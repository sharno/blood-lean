import Blood.Compiler.Machine
import Tests.Fixtures

namespace Blood.Compiler.Tests.Scalars
open Fixtures Machine

private def empty : Memory := ⟨fun _ => 0, fun _ => 0⟩
private def pair (x y : Nat) : Memory := ((empty.write (slot 0) x).write (slot 1) y)

private def call (b : Body) (m : Memory) (fuel : Nat := 8) : Option Observation :=
  (Machine.run b fuel (start b m)).map Machine.observe

private def after (b : Body) (m : Memory) (fuel : Nat) (a : Address) : Option Nat := do
  let .returned _ f ← Machine.run b fuel (start b m) | none
  return f.memory.value a

example : [checkedAdd, wrapped, quotient, maximum, shifted, score, write, reader,
    sliceRead, sliceWrite, countdown, drain].all Body.scalarBody = true := by decide
example : [choose, pick, getToken, sliceLoan, Fixtures.flip].any Body.scalarBody = false := by
  decide

-- A real graph instantiated at every unsigned input, for any observation length.
private def addition : Verified checkedAdd := (verify checkedAdd 12).get (by decide)

example (x : Nat) (range : x < modulus) (n : Nat) :
    let m := empty.write (slot 0) x
    ∃ out, Machine.run checkedAdd n (start checkedAdd m) = some out ∧ Safe checkedAdd m out := by
  have typed : empty.Typed checkedAdd := cleared_typed checkedAdd (fun _ => 0)
  exact sound addition (by decide) (typed.write (ty := .int false 64) (by decide) range) n

-- Symbolic execution through the actual exported arithmetic graph.
example (x : Nat) : call wrapped (pair x 0) 1 = some (.value ((x + 1) % modulus)) := by rfl

example : call wrapped (pair (modulus - 1) 0) = some (.value 0) := by decide
example : call checkedAdd (pair (modulus - 1) 0) = some (.trap .overflow) := by decide
example : call checkedAdd (pair 41 0) = some (.value 42) := by decide
example : call quotient (pair 122 4) = some (.value 30) := by decide
example : call quotient (pair 1 0) = some (.trap .zeroDivisor) := by decide
example : call shifted (pair 7 2) = some (.value 27) := by decide
example : call shifted (pair 2 64) = some (.trap .shift) := by decide

example : call maximum (pair 5 6) = some (.value 6) := by decide
example : call maximum (pair 42 6) = some (.value 42) := by decide
example : call maximum (pair 3 3) = some (.value 3) := by decide

private def scoreField : Place := ⟨.local 0, [.field 1]⟩
private def game (points : Nat) : Memory := empty.write scoreField points

example : call drain (game 3) 4 = some (.running 3) := by decide
example : call drain (game 3) 12 = some (.value 0) := by decide
example : after drain (game 3) 12 ⟨.local 0, [.field 1]⟩ = some 0 := by decide
example : call drain (game 0) 6 = some (.value 0) := by decide

private def row (n : Nat) : Address := ⟨.local 0, [.index ⟨n⟩]⟩
private def rows (i : Nat) : Memory :=
  ⟨fun a => if a = row 0 then 4 else if a = row 1 then 9
            else if a = ⟨.local 1, []⟩ then i else 0, fun _ => 2⟩

example : call sliceRead (rows 1) = some (.value 9) := by decide
example : call sliceRead (rows 2) = some (.trap (.bounds ⟨.local 0, [.index 0]⟩)) := by decide
example : after sliceWrite (rows 1) 1 (row 0) = some 4 := by decide
example : after sliceWrite (rows 1) 1 (row 1) = some 42 := by decide
example : call sliceWrite (rows 2) = some (.trap (.bounds ⟨.local 0, [.index 1]⟩)) := by decide

-- An uninitialized payload never supplies a value, even when the underlying
-- memory happens to contain a valid bit representation.
private def noOperand : Body :=
  { checkedAdd with blocks := [⟨[.pure 2 (.binary .add) [.temp 1, .temp 0] .checked], .ret 2⟩] }
example : noOperand.typed = true := by decide
example : (verify noOperand 10).isSome = false := by decide
example : call noOperand empty = none := by decide

end Blood.Compiler.Tests.Scalars
