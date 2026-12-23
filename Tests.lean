import Blood

namespace Blood.Tests

private def name : Field := ⟨"name"⟩
private def score : Field := ⟨"score"⟩
private def game : Field := ⟨"game"⟩

-- The same caller and mutable parameter, with two different callees.
private def advance : Program 1 := fun _ => .write [score]
private def rename : Program 1 := fun _ => .write [name]
private def update : Cmd 1 := .call 0 []
private def scoreOnly : Summary 1 := fun _ => [[score]]

example : accepts advance scoreOnly update [name] = true := by decide
example : accepts rename (fun _ => [[name]]) update [name] = false := by decide
example : validate rename scoreOnly = false := by decide
example : accepts advance scoreOnly update [] = false := by decide
example : accepts advance scoreOnly update [score, name] = false := by decide
example : accepts advance scoreOnly (.call 0 [game]) [game, name] = true := by decide
example : accepts advance scoreOnly (.call 0 [game]) [game] = false := by decide

-- An overestimate is valid but can cost precision.
example : validate advance (fun _ => [[]]) = true := by decide
example : accepts advance (fun _ => [[]]) update [name] = false := by decide

-- The first function calls the second on a nested receiver. The second can recur.
private def nested : Program 2
  | 0 => .call 1 [game]
  | 1 => .choice (.write [score]) (.seq (.write [score]) (.call 1 []))

private def nestedWrites : Summary 2
  | 0 => [[game, score]]
  | 1 => [[score]]

example : accepts nested nestedWrites (.call 0 []) [game, name] = true := by decide
example : accepts nested nestedWrites (.call 0 []) [game, score] = false := by decide
example : validate nested (fun _ => []) = false := by decide
example : validate nested (fun _ => [[score]]) = false := by decide

-- A change hidden in either branch must be included, even under mutual recursion.
private def alternating : Program 2
  | 0 => .call 1 []
  | 1 => .choice (.call 0 []) (.write [name])

example : validate alternating (fun _ => [[score]]) = false := by decide
example : validate alternating (fun _ => [[name]]) = true := by decide

-- Exhibit a real execution and an actual change. This rules out a vacuous
-- test where the checker accepts but no matching write can take place.
private def fields (key : Field) : Option Value :=
  if key = name then some (.scalar 42) else if key = score then some (.scalar 0) else none

private def scored : Value :=
  .record fun key => if key = score then some (.scalar 1) else fields key

example : scored.read [name] = some (.scalar 42) ∧ scored.read [score] = some (.scalar 1) := by
  have run : Trace advance [([], update)] [[score]] :=
    .step .call (.step .write .stop)
  have effects : ApplyWrites (.record fields) [[score]] scored :=
    .cons (.field (child := .scalar 0) rfl .replace) .done
  have ok : accepts advance scoreOnly update [name] = true := by decide
  rw [view_preserved ok run effects]
  exact ⟨rfl, rfl⟩

end Blood.Tests
