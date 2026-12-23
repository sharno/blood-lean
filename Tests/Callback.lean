import Blood.Compiler.Callback.Link
import Tests.Fixtures

namespace Blood.Compiler.Callback.Tests
open Fixtures

private def accepted (proc : Procedure) := (verify callbacks proc 100).isSome

example : callbacks.length = 8 := by decide
example : driver callOnce = some 0 ∧ driver callTwice = some 1 := by decide
example : (callbacks.drop 2).all accepted = true := by decide

private def twice : Verified callbacks repeatPair := (verify callbacks repeatPair 100).get (by decide)
private def permuted : Verified callbacks applyPair := (verify callbacks applyPair 100).get (by decide)

example {m : Memory} (ok : m.Typed repeatPair.outer.body) (n : Nat) :
    ∃ out, execute callbacks repeatPair m n = some out ∧ Safe twice.plan m out :=
  twice.sound ok n

example (m : Memory) (n : Nat) :
    localValue (permuted.plan.frame m n) 0 = localValue m 1 :=
  capture_value (by decide) m n

private def observe : State → Machine.Observation
  | .active _ pc _ => .running pc
  | .returned n => .value n
  | .trapped t => .trap t

private def test (proc : Procedure) (args : List Nat) (fuel : Nat := 12) :
    Option Machine.Observation :=
  let m : Memory := ⟨fun a => match a.root with
      | .local i => args[i]?.getD 0
      | .temp _ | .arena _ => 0, fun _ => 0⟩
  (execute callbacks proc m fuel).map observe

example : test applyPlain [9] = some (.value 10) := by decide
example : test applyCaptured [7, 4] = some (.value 11) := by decide
example : test applyPair [3, 10, 4] = some (.value 11) := by decide
example : test applyChoice [7, 4, 1] = some (.value 4) := by decide
example : test applyChoice [7, 4, 0] = some (.value 7) := by decide
example : test repeatCapture [3, 4] = some (.value 36) := by decide
example : test repeatPair [3, 2, 4] 1 = some (.running 0) := by decide
example : test repeatPair [3, 2, 4] 2 = some (.value 44) := by decide
example : test repeatCapture [2, 2^62] 2 = some (.trap .overflow) := by decide

-- Preserve all stored types but permute the capture list or the remapping.
private def remap (change : Literal → Literal) : Procedure :=
  {applyPair with literals := applyPair.literals.map change}

example : accepted (remap fun l => {l with captures := l.captures.reverse}) = false := by decide
example : accepted (remap fun l => {l with order := [0, 1, 3, 2]}) = false := by decide
example : accepted (remap fun l => {l with modes := [.view, .move]}) = false := by decide

-- A driver that tries to retain a closure or send it back fails to decode.
private def alter (ops : List Op) (result : Nat) : Procedure :=
  let decl := callOnce.outer
  let b := {decl.body with blocks := [⟨ops, .ret result⟩]}
  {callOnce with outer := {decl with body := b}}

private def read : Op := .read 0 ⟨slot 0, .value, .copy⟩
private def call : Op := .invoke 1 1 [.temp 0] [.view]

example : driver (alter [read, call, .fill (slot 1) 1] 1) = none := by decide
example : driver (alter [read, call] 0) = none := by decide
example : driver (alter [read, .invoke 1 1 [.temp 2] [.view]] 1) = none := by decide
example : (verify (callOnce :: callbacks) applyPlain 100).isSome = false := by decide

end Blood.Compiler.Callback.Tests
