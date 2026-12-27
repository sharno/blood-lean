import Blood.Scalar.BIR.Program

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

open Compiler.Machine

/-- A failed required predicate is undefined behavior for this model.
A failed runtime check records its precise trap. -/
def failure (guard : Guard) (reason : Trap) : Option (Except Trap Frame) :=
  match guard with
  | .runtime => some (.error reason)
  | .required => none

/-- Interpret physical instructions in order. A stuck computation has
no observable answer and cannot certify a removed check. -/
def executeBlock : List Inst → Frame → Option (Except Trap Frame)
  | [], f => some (.ok f)
  | i :: rest, f => do
    let tags ← Compiler.execute i.op f.store
    let a ← i.op.action
    match a.eval f.memory with
    | .error t => failure i.guard t
    | .ok m => executeBlock rest ⟨tags, m⟩

/-- The terminator runs only after success of every instruction. -/
def next (p : Program) (pc : Nat) (f : Frame) : Option State := do
  let block ← p.blocks[pc]?
  match ← executeBlock block.code f with
  | .error reason => return .trapped reason
  | .ok out =>
    if available block.term out.store then dispatch out block.term else none

/-- Execute a finite number of blocks, preserving a final state once
it is reached. -/
def run (p : Program) : Nat → State → Option State
  | 0, st => some st
  | n + 1, .live pc f => (next p pc f).bind (run p n)
  | _ + 1, st@(.returned ..) | _ + 1, st@(.trapped _) => some st

/-- Observable answer according to the optimized instructions. -/
def Program.eval (p : Program) (m : Memory) (budget : Nat) : Option LLVM.Answer :=
  (run p budget (start p.body m)).bind project

end Blood.Scalar.BIR
