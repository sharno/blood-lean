import Blood.Prove.Blocks.Body

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Order

/-- Arguments to the ordering implementation. -/
abbrev cmpArgs : Context := [("a", .self), ("b", .self)]

/-- The key comparison uses no block-id tie breaker. -/
def compareKeys : Term cmpArgs .ordering :=
  .cmp (.rank (read "a")) (.rank (read "b"))

/-- Every RankedBlock participates in the order. -/
def unordered : Term [("_v", .self)] .bool := .no

/-- Both methods of the actual Ord implementation. -/
def implementation : String × String × List Surface.Function :=
  ("Ord", "RankedBlock",
    [header .method "cmp" cmpArgs .ordering compareKeys.erase,
     header .method "unordered" [("_v", .self)] .bool unordered.erase])

theorem compare_eq (a b : Ranked) :
    compareKeys.eval (a, b, ()) = some (compare a.rank b.rank) := rfl

theorem unordered_eq (a : Ranked) : unordered.eval (a, ()) = some false := rfl

/-- Arguments to the block-ordering function. -/
abbrev params : Context := [("xs", .ids), ("rank", .buffer)]

private def item (i : Fin (2^64)) : Term params .size :=
  .index (read "xs") (.num i)

/-- The only explicit two-item comparison keeps the left item on equality. -/
def two : Term params .ids :=
  .choose (.le (.get (read "rank") (item 0)) (.get (read "rank") (item 1)))
    (.pair (item 0) (item 1)) (.pair (item 1) (item 0))

/-- Compute every rank once, then sort and project without capturing
the rank table in a closure. -/
def many : Body .ids params :=
  .bind "out" (.decorate "x" (read "xs")
    (.record (.get (read "rank") (read "x")) (read "x"))) <|
  .perform (.sort (localRef "out")) <|
  .value (.unpack "r" (read "out") (.block (read "r")))

/-- The complete ordering routine, including both short-vector paths. -/
def program : Body .ids params :=
  .early (.test .le (.len (read "xs")) (.num 1)) (.copy (read "xs")) <|
  .early (.test .eq (.len (read "xs")) (.num 2)) two many

/-- Exact read of one sort key from the parameter table. -/
def decorate (rank : List UInt32) (x : Nat) : Option Ranked := do
  return ⟨← rank[x]?, x⟩

/-- Pure reference calculation preserving failed table lookups and
the unmodified parameters, including the incoming vector. -/
def arrange (ops : Ops) (xs : List Nat) (rank : List UInt32) : Option (List Nat) := do
  if xs.length ≤ 1 then return xs
  if xs.length = 2 then
    let a ← xs[0]?
    let b ← xs[1]?
    if (← rank[a]?) ≤ (← rank[b]?) then return [a, b] else return [b, a]
  return (ops.sort (← xs.mapM (decorate rank))).map Ranked.block

theorem project (rows : List Ranked) :
    (rows.mapM (m := Option) (fun r => some r.block)) = some (rows.map Ranked.block) := by
  induction rows with
  | nil => rfl
  | cons h xs ih => simp [ih]

theorem many_eq (ops : Ops) (budget : Nat) (xs : List Nat) (rank : List UInt32) :
    many.run ops budget (xs, rank, ()) =
      (xs.mapM (decorate rank)).map fun rows =>
        ((ops.sort rows).map Ranked.block, xs, rank, ()) := by
  dsimp [many, Body.run, Term.eval, Effect.run, read, localRef, resolve, Ref.get, Ref.set,
    Option.get, Option.bind, Option.map, Bind.bind, Pure.pure]
  simp only [project]
  change ((xs.mapM (decorate rank)).bind fun rows =>
    some ((ops.sort rows).map Ranked.block, xs, rank, ())) = _
  cases xs.mapM (decorate rank) <;> rfl

end Order

end Blood.Prove.Blocks
