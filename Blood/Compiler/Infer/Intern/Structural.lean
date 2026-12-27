import Blood.Compiler.Infer.Intern.Model

namespace Blood.Compiler.Infer.Intern.Structural

/-- The word step and finish use the wrapping semantics in ir/hash.blood
and ir/ty.blood. Each component is widened before it enters the fold. -/
def mix (acc word : UInt64) : UInt64 := (acc ^^^ word) * 1099511628211

/-- Finish the in-memory table hash. -/
def finish (h : UInt64) : UInt64 :=
  let x := (h ^^^ (h >>> 33)) * 0xff51afd7ed558ccd
  x ^^^ (x >>> 33)

/-- The forwarding flag precedes the actual slot numbers. -/
def path (slots : List Nat) (forwarded : Bool) : List Nat :=
  slots.length :: forwarded.toNat :: slots

/-- Binder tag and type ordinal alternate after the initial count. -/
def params (ps : List (Binder × Nat)) : List Nat :=
  ps.length :: ps.flatMap fun (binder, id) =>
    let tag := match binder with | .view => 1 | .mut => 2 | .move => 3
    [tag, id]

/-- Input words in the order used by the nineteen TyNode cases. -/
def words : Ty → List Nat
  | .unit => [1]
  | .never => [2]
  | .bool => [3]
  | .int signed bits => [4, signed.toNat, bits]
  | .float bits => [5, bits]
  | .text => [6]
  | .named slots forwarded args => 7 :: (path slots forwarded ++ args.length :: args)
  | .param i => [8, i]
  | .slice elem => [9, elem]
  | .array len elem => [10, len, elem]
  | .tuple items => 11 :: items.length :: items
  | .simd lane width => [12, lane, width]
  | .buf elem => [13, elem]
  | .fn ps ret => 14 :: (params ps ++ [ret])
  | .closure ps ret forwards => 15 :: (params ps ++ [ret, forwards.toNat])
  | .view elem => [16, elem]
  | .mut elem => [17, elem]
  | .variant slots forwarded index => 18 :: (path slots forwarded ++ [index])
  | .infer v => [19, v]

/-- A concrete choice of the arbitrary row hash for native comparisons. -/
def hash (row : Ty) : UInt64 :=
  finish ((words row).foldl (fun h word => mix h word.toUInt64) 14695981039346656037)

end Blood.Compiler.Infer.Intern.Structural
