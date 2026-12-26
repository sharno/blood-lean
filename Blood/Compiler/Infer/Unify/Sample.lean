import Blood.Compiler.Infer.Unify.Journal
import Blood.Compiler.Infer.Bind.Certificate
import Blood.Compiler.Infer.Union.Sample

namespace Blood.Compiler.Infer.Unify

/-- A native call in the upstream TyFx harness. The harness uses
Sigs.empty, so even a nonempty path has no first hop. -/
structure Sample where
  /-- Body type table before the transaction. -/
  nodes : List Ty
  /-- All observed mutable columns at entry. -/
  before : Occurs.State
  /-- Expected type id. -/
  left : TypeId
  /-- Actual type id. -/
  right : TypeId
  /-- Policy passed to the public entry point. -/
  rel : Types.Rel
  /-- Complete diagnostic, absent on success. -/
  failure : Option UnifyErr
  /-- Includes scratch state that survives rollback. -/
  after : Occurs.State
deriving DecidableEq

namespace Sample

/-- Recover the immutable inputs. -/
def goal (x : Sample) : Goal := ⟨x.nodes, fun _ => none, x.left, x.right, x.rel⟩

/-- Observed answer and state in interpreter order. -/
def expected (x : Sample) : Response :=
  (match x.failure with | none => .ok () | some e => .error e, x.after)

/-- The depth is a sufficient budget for a particular replay. A run
that uses it up cannot be certified as any compiler outcome. -/
def agrees (depth : Nat) (x : Sample) : Bool :=
  let t := x.before.arena.table
  certify x.nodes x.before && (!t.marks.isEmpty || t.undo.isEmpty) &&
    decide (t.marks.length + 1 < 2^64) &&
    (transaction (solve depth) x.before x.goal).any fun (result, post) =>
      decide (failureOf result = x.failure) && decide (post = x.after)

end Sample
end Blood.Compiler.Infer.Unify
