import Blood.LiveGraph

namespace Blood.Tests.LiveGraph
open Graph Moves

private def a : Field := ⟨"a"⟩
private def b : Field := ⟨"b"⟩
private def loans : Loans 2
  | 0 => [[a]]
  | 1 => [[b]]

-- Holder 0 is last read before entering the loop. Holder 1 is used in
-- its body and at the exit. A later iteration may revisit that read.
private def uses : Sites 5 2
  | 0 => [0]
  | 1 => []
  | 2 => [1]
  | 3 => []
  | 4 => [1]

private def loop (key : Field) : Code Op 5
  | 0 => .act (.atPath .read []) 1
  | 1 => .branch 2 4
  | 2 => .act (.atPath .take [key]) 3
  | 3 => .act (.atPath .fill [key]) 1
  | 4 => .exit .success

example : validateLoans (loop a) loans uses (inferLive (loop a) uses) = true := by decide
example : validateLoans (loop b) loans uses (inferLive (loop b) uses) = false := by decide
example : validateLoans (loop a) loans uses uses = false := by decide
example : validateLoans (loop a) loans uses (fun _ => []) = false := by decide

private def loopUse : Sites 5 2 := fun pc => if pc = 2 then [1] else []

-- Even with no use at the exit, the back edge keeps the view live.
example : validateLoans (loop b) loans loopUse (inferLive (loop b) loopUse) = false := by decide
example : validateLoans (loop a) loans loopUse (inferLive (loop a) loopUse) = true := by decide
example : validateLoans (loop a) (fun _ => [[a], [b]]) loopUse
    (inferLive (loop a) loopUse) = false := by decide

-- A mutation in the other arm need not preserve a view used only on return.
private def fork : Code Op 4
  | 0 => .branch 1 3
  | 1 => .act (.atPath .take [a]) 2
  | 2 => .trap
  | 3 => .exit .success

private def onReturn : Sites 4 2 := fun pc => if pc = 3 then [0] else []
example : validateLoans fork loans onReturn (inferLive fork onReturn) = true := by decide

end Blood.Tests.LiveGraph
