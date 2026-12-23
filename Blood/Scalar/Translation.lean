import Blood.Scalar.Source
import Blood.Compiler.Machine
import Blood.LLVM.Eval

/-! A validation statement is about three particular representations.
Pre-codegen execution and target execution must independently agree with
the source, including the identity of a trap. -/
namespace Blood.Scalar
open Blood.Compiler Blood.Compiler.Machine
open Blood.LLVM (Answer)

/-- Scalar argument locations in the checked graphs. -/
def pair (x y : Nat) : Memory :=
  ⟨fun a => match a.root, a.steps with
    | .local 0, [] => x
    | .local 1, [] => y
    | _, _ => 0, fun _ => 0⟩

/-- An actual slice. A read through an invalid index must never see the
arbitrary backing contents outside the allocation. -/
def array (xs : Slice) (i : U64) (outside : Nat) : Memory :=
  ⟨fun a => match a.root, a.steps with
    | .local 0, [.index j] => if h : j.position < xs.size then (xs.read ⟨j.position, h⟩).val else outside
    | .local 1, [] => i.val
    | _, _ => 0, fun _ => xs.size⟩

/-- The successful outcomes common to these graphs and the emitted code.
Live states, other traps and stuck states cannot witness an agreement. -/
def project : State → Option Answer
  | .returned n _ => some (.value n)
  | .trapped .overflow => some .overflow
  | .trapped .shift => some .shift
  | .trapped .zeroDivisor => some .division
  | .trapped (.bounds _) => some .bounds
  | .trapped .explicit | .live .. => none

/-- Observe a checked graph up to the supplied block bound. -/
def graphAt (b : Body) (m : Memory) (n : Nat) : Option Answer :=
  (run b n (start b m)).bind project

/-- Four blocks suffice for both paths of the initial diamond. -/
def graph (b : Body) (m : Memory) : Option Answer := graphAt b m 4

/-- Once an actual return or trap has been observed, further steps
cannot affect it. A running or stuck computation has no answer. -/
theorem graph_more {b : Body} {m : Memory} {n : Nat} {a : Answer}
    (observed : graphAt b m n = some a) (extra : Nat) :
    graphAt b m (n + extra) = some a := by
  obtain ⟨st, ran, result⟩ := Option.bind_eq_some_iff.mp observed
  rw [graphAt, ← run_add, ran, Option.bind_some]
  cases st with
  | live => contradiction
  | trapped | returned => cases extra <;> exact result

/-- The same binding order for source and machine arguments. -/
def memory : (k : ABI) → Inputs k → Nat → Memory
  | .unary, x, _ => pair x.val 0
  | .binary, (x, y), _ => pair x.val y.val
  | .slice, (xs, i), outside => array xs i outside

/-- The observed source result has no stuck or running case. -/
def answer : Result → Answer
  | .ok n => .value n.val
  | .error .overflow => .overflow
  | .error .shift => .shift
  | .error .division => .division
  | .error .bounds => .bounds

/-- A translation associates a Blood definition with a checked-body
projection and a target function. -/
structure Translation where
  /-- Source syntax. -/
  src : Definition
  /-- Pre-codegen graph from the compiler probe. -/
  ir : Body
  /-- Target before LLVM optimization. -/
  dst : LLVM.Function
  /-- Proof that the target accepts exactly these arguments. -/
  signature : src.abi = dst.abi

/-- Transfer a source argument tuple, with no representation changes. -/
def Translation.args (t : Translation) (a : Inputs t.src.abi) : Inputs t.dst.abi :=
  t.signature ▸ a

/-- Finite search limits for certification, graph recovery and LLVM
specialization. They do not bound the input values. -/
structure Budget where
  /-- Ownership certificate search. -/
  ownership : Nat
  /-- Checked graph blocks. -/
  graph : Nat
  /-- LLVM blocks. -/
  llvm : Nat

/-- A completed validation covers all inputs, arbitrary initial bytes
outside the slice, and independently extensible execution budgets. -/
structure Translation.ValidAt (t : Translation) (budget : Budget) : Prop where
  /-- The target is the named definition. -/
  symbol : t.src.name = t.dst.name
  /-- The exported code passes the independent ownership and type checks. -/
  checked : Nonempty (Verified t.ir)
  /-- The payload machine supports every operation. -/
  scalar : t.ir.scalarBody = true
  /-- Every evaluation has the source value or reaches its specific trap. -/
  runs : ∀ (a : Inputs t.src.abi) (outside graphExtra llvmExtra : Nat),
    graphAt t.ir (memory t.src.abi a outside) (budget.graph + graphExtra) =
      some (answer (t.src.call a)) ∧
    t.dst.eval (budget.llvm + llvmExtra) (t.args a) = some (answer (t.src.call a))

/-- Budgets sufficient for the initial compiler corpus. -/
def standard : Budget := ⟨32, 4, 6⟩

/-- Validation for the initial corpus. -/
abbrev Translation.Valid (t : Translation) := t.ValidAt standard

end Blood.Scalar
