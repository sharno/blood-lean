import Blood.Compiler.Infer.Bind.Certificate
import Blood.Compiler.Infer.Union.Sample

namespace Blood.Compiler.Infer

/-- One native call before and after executing bind_var. -/
structure BindingSample where
  /-- Interned type table, unchanged by a bind. -/
  nodes : List Ty
  /-- Table including scratch before the call. -/
  before : Occurs.State
  /-- Variable argument before lookup. -/
  variableId : Var
  /-- Type argument before resolution. -/
  target : TypeId
  /-- The entire diagnostic, if any. -/
  failure : Option UnifyErr
  /-- All observed output columns. -/
  after : Occurs.State
deriving DecidableEq

/-- Construct the result independently from the supplied observations. -/
def BindingSample.expected (s : BindingSample) : Response :=
  (match s.failure with | none => .ok () | some e => .error e, s.after)

/-- A trace with an invalid precondition cannot witness agreement. -/
def BindingSample.agrees (s : BindingSample) : Bool :=
  certify s.nodes s.before && isFree s.before.arena s.variableId &&
    (s.before.bindVar s.nodes s.variableId s.target).any fun (out, post) =>
      decide (failureOf out = s.failure) && decide (post = s.after)

end Blood.Compiler.Infer
