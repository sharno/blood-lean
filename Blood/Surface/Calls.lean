import Blood.Surface.Syntax

namespace Blood.Surface

mutual
/-- Functions named in an expression. Method calls have primitive
semantics here, but their receiver and arguments can still call helpers. -/
def Expr.calls : Expr → List String
  | .var .. | .number .. | .specialize .. | .implicitTag .. | .skip | .next => []
  | .field e _ | .unary _ e | .isTag e _ | .assign _ e | .leave e | .discardOrBreak e
  | .lambda _ e | .fails _ _ e | .raise e | .propagate e | .recur e => e.calls
  | .unitValue => []
  | .typeArgs e _ | .byMut e | .byMove e | .breakWith e | .forever e => e.calls
  | .vector args => args.calls
  | .errdefer a b
  | .index a b | .pair a b | .binary _ a b | .bind _ _ a b | .bindPair _ _ a b | .sequence a b
  | .update _ a b | .iterate _ _ a b
  | .orAssert a b | .orReturn a b | .orBreak a b | .requires a b | .loopElse a b
  | .comprehension _ a b | .whileLoop a b | .store a b | .forEach _ a b =>
    a.calls ++ b.calls
  | .call f args => match f with
    | .var name | .typeArgs (.var name) _ => name :: args.calls
    | _ => f.calls ++ args.calls
  | .record head fields => head.calls ++ fields.calls
  | .branch test yes no | .early test yes no | .unpack _ test yes no
  | .unpackBlock _ test yes no | .unpackPair _ _ test yes no
  | .destructure _ test yes no | .rangeLoop _ _ test yes no | .rangeMap _ test yes no =>
    test.calls ++ yes.calls ++ no.calls
  | .casesOf subject arms | .handle subject arms => subject.calls ++ arms.calls

/-- Direct callees in the argument expressions. -/
def Args.calls : Args → List String
  | .nil => []
  | .cons x xs => x.calls ++ xs.calls

/-- Direct callees in a record literal. -/
def Fields.calls : Fields → List String
  | .nil | .rest => []
  | .cons _ x xs => x.calls ++ xs.calls

/-- Patterns are static keys. Only the bodies of arms can call functions. -/
def Arms.calls : Arms → List String
  | .nil | .forward => []
  | .cons _ x xs => x.calls ++ xs.calls
  | .guarded _ c x xs => c.calls ++ x.calls ++ xs.calls
end

end Blood.Surface
