import Blood.Cycles

namespace Blood.Tests.Cycles
open Graph Moves

private def left : Field := ⟨"left"⟩
private def right : Field := ⟨"right"⟩
private def keys : Fields := ⟨left, right, by decide⟩
private def start : Frame Unit := ⟨.pair keys (.atom ()) (.atom ()), [], []⟩
private def takeLeft : Op := .atPath .take [left]
private def fillLeft : Op := .atPath .fill [left]

-- Every iteration takes the left field, reads its sibling, then restores it.
private def loop (read : Path) (tag : Exit) : Code Op 5
  | 0 => .branch 1 4
  | 1 => .act takeLeft 2
  | 2 => .act (.atPath .read read) 3
  | 3 => .act fillLeft 0
  | 4 => .exit tag

example : (certify (loop [right] .success) step Frame.ready 0 start 6).isSome := by decide
example : (certify (loop [right] .failure) step Frame.ready 0 start 6).isSome := by decide
example : (certify (loop [right] .success) step Frame.ready 0 start 5).isSome = false := by decide
example : (certify (loop [left] .success) step Frame.ready 0 start 6).isSome = false := by decide
example : (certify (loop [] .failure) step Frame.ready 0 start 6).isSome = false := by decide

-- A lie at the header cannot hide the second attempt to move the same field.
private def broken : Code Op 2
  | 0 => .act takeLeft 1
  | 1 => .branch 0 1

example : Graph.validate broken step Frame.ready (fun _ => [start]) 0 start = false := by decide
example : (certify broken step Frame.ready 0 start 10).isSome = false := by decide

private def stopWithHole (stop : Block Op 2) : Code Op 2
  | 0 => .act takeLeft 1
  | 1 => stop

example : (certify (stopWithHole (.exit .success)) step Frame.ready 0 start 2).isSome = false := by
  decide
example : (certify (stopWithHole (.exit .failure)) step Frame.ready 0 start 2).isSome = false := by
  decide
example : (certify (stopWithHole .trap) step Frame.ready 0 start 2).isSome := by decide

-- Both predecessors of a join must be checked. A hole is allowed on a diverging path.
private def join (last : Block Op 3) : Code Op 3
  | 0 => .branch 1 2
  | 1 => .act takeLeft 2
  | 2 => last

example : (certify (join (.exit .success)) step Frame.ready 0 start 8).isSome = false := by decide
example : (certify (join (.act (.atPath .read [right]) 2)) step Frame.ready 0 start 8).isSome := by
  decide

end Blood.Tests.Cycles
