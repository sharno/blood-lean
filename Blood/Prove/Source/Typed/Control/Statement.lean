import Blood.Prove.Source.Typed.Control.Loop
import Blood.Prove.Source.Typed.Control.Guard

namespace Blood.Prove.Source.Typed.Control

/-- Operations beyond pure evaluation: a command may update its
typed environment, optionally producing a fresh let-bound value. -/
structure Actions (L : Language) where
  /-- Supported collection and element kind pairs. -/
  Element : L.Kind → L.Kind → Type
  /-- Optional wrapper and payload type. -/
  Optional : L.Kind → L.Kind → Type
  /-- An effect either names a result kind or returns unit. -/
  Op : L.Scope → Option L.Kind → Type
  /-- Keep the syntax of each operation and its arguments. -/
  erase : {Γ : L.Scope} → {k : Option L.Kind} → Op Γ k → Surface.Expr

/-- A pure local algorithm has no external mutations. -/
abbrev pureActions (L : Language) : Actions L where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := fun _ _ => Empty
  erase := Empty.elim

variable {L : Language} {A : Actions L}

/-- Procedure calls have a unit result. -/
abbrev Output {K : Type} (V : K → Type) : Option K → Type
  | none => Unit
  | some k => V k

/-- Local variables are interpreted by the same language as imports. -/
structure Runtime (A : Actions L) extends Meaning L where
  /-- Capture the collection in iteration order. -/
  items : {a b : L.Kind} → A.Element a b → Value a → List (Value b)
  /-- None here denotes an absent payload after a successful read. -/
  payload : {a b : L.Kind} → A.Optional a b → Value a → Option (Value b)
  /-- An operation reads the caller's environment and supplies all
  updates together with any returned value. -/
  act : {Γ : L.Scope} → {k : Option L.Kind} → A.Op Γ k → Environment Value Γ →
      Option (Output Value k × Environment Value Γ)

/-- Give pure locals the ordinary interpretation of their expressions. -/
abbrev localOnly (M : Meaning L) : Runtime (pureActions L) where
  toMeaning := M
  items := Empty.elim
  payload := Empty.elim
  act := Empty.elim

mutual
/-- A typed statement. The result kind is separate from local kinds
so a return propagates out of all nested loops. -/
inductive Stmt (A : Actions L) (r : Option L.Kind) : L.Scope → Type where
  /-- A lexical block with no further statements. -/
  | skip {Γ} : Stmt A r Γ
  /-- Execute a body under its declared precondition. -/
  | requires {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- Final expression of a value-returning routine. -/
  | result {Γ k} (typed : r = some k) (value : Term L Γ k) : Stmt A r Γ
  /-- A final expression can update mutable arguments before returning. -/
  | resultEffect {Γ k} (typed : r = some k) (op : A.Op Γ (some k)) : Stmt A r Γ
  /-- An explicit return, including one in the final conditional of a loop. -/
  | exitValue {Γ k} (typed : r = some k) (value : Term L Γ k) : Stmt A r Γ
  /-- Conditional return in a value-returning routine. -/
  | early {Γ k} (typed : r = some k) (test : Term L Γ L.truth) (value : Term L Γ k)
      (tail : Stmt A r Γ) : Stmt A r Γ
  /-- An early return may refer to the names bound in its pattern. -/
  | earlyLet {Γ k s Δ} (typed : r = some k) (x : Term L Γ s) (pattern : L.Pattern s Δ)
      (value : Term L (Δ ++ Γ) k) (tail : Stmt A r Γ) : Stmt A r Γ
  /-- Mutations in the return expression survive the pattern scope. -/
  | earlyEffect {Γ k s Δ} (typed : r = some k) (x : Term L Γ s) (pattern : L.Pattern s Δ)
      (op : A.Op (Δ ++ Γ) (some k)) (tail : Stmt A r Γ) : Stmt A r Γ
  /-- Return from a procedure. -/
  | leave {Γ} (typed : r = none) : Stmt A r Γ
  /-- Conditional return from a procedure. -/
  | leaveIf {Γ} (typed : r = none) (test : Term L Γ L.truth) (tail : Stmt A r Γ) : Stmt A r Γ
  /-- Stop the nearest loop when the discarded optional payload is absent.
  The operation reports presence, without exposing a payload. -/
  | discardOrBreak {Γ} (op : A.Op Γ (some L.truth)) : Stmt A r Γ
  /-- Skip an iteration. -/
  | next {Γ} : Stmt A r Γ
  /-- Continue with a new loop argument. -/
  | recur {Γ} (index : Term L Γ L.size) : Stmt A r Γ
  /-- The loop argument is fresh on each visit. -/
  | indexed {Γ k} (typed : r = some k) (name : String) (note : Annotation)
      (start : Term L Γ L.size) (body : Stmt A r ((name, L.size) :: Γ)) : Stmt A r Γ
  /-- Leave the nearest loop without yielding a value. -/
  | stop {Γ} : Stmt A r Γ
  /-- A break supplying a value of the routine's result type. -/
  | yieldValue {Γ k} (typed : r = some k) (value : Term L Γ k) : Stmt A r Γ
  /-- Bind a value loop whose result type agrees with the function's. -/
  | bindLoop {Γ k} (typed : r = some k) (name : String) (note : Annotation)
      (loopBody : Stmt A r Γ) (tail : Stmt A r ((name, k) :: Γ)) : Stmt A r Γ
  /-- A value loop in tail position. -/
  | loopResult {Γ k} (typed : r = some k) (loopBody : Stmt A r Γ) : Stmt A r Γ
  /-- Bind an immutable expression's result. -/
  | bind {Γ k} (name : String) (note : Annotation) (value : Term L Γ k)
      (tail : Stmt A r ((name, k) :: Γ)) : Stmt A r Γ
  /-- Destructure a pair in one evaluation. The pattern must bind
  exactly the two names in the written order. -/
  | bindPair {Γ k a b} (left right : String) (value : Term L Γ k)
      (pattern : L.Pattern k [(left, a), (right, b)])
      (pair : L.pattern pattern = .pair (.var left) (.var right))
      (tail : Stmt A r ((left, a) :: (right, b) :: Γ)) : Stmt A r Γ
  /-- Bind the payload on success or leave with the indicated value. -/
  | bindOrReturn {Γ a b k} (name : String) (note : Annotation) (typed : r = some k)
      (wrap : A.Optional a b) (value : Term L Γ a) (fallback : Term L Γ k)
      (tail : Stmt A r ((name, b) :: Γ)) : Stmt A r Γ
  /-- Pattern binding spells out the failure arm before entering the new scope. -/
  | unpack {Γ a b k} (name : String) (typed : r = some k)
      (wrap : A.Optional a b) (value : Term L Γ a) (fallback : Term L Γ k)
      (tail : Stmt A r ((name, b) :: Γ)) : Stmt A r Γ
  /-- Bind a mutating operation's result. -/
  | effect {Γ k} (name : String) (note : Annotation) (op : A.Op Γ (some k))
      (tail : Stmt A r ((name, k) :: Γ)) : Stmt A r Γ
  /-- Side effect without a result. -/
  | act {Γ} (op : A.Op Γ none) : Stmt A r Γ
  /-- Assign an expression to a resolved local. -/
  | assign {Γ name k} (dst : Ref name k Γ) (value : Term L Γ k) : Stmt A r Γ
  /-- A failed unwrap returns before the assignment takes place. -/
  | assignOrReturn {Γ name a b k} (typed : r = some k) (dst : Ref name b Γ)
      (wrap : A.Optional a b) (value : Term L Γ a) (fallback : Term L Γ k) : Stmt A r Γ
  /-- Preserve the current destination if the lookup ends the loop. -/
  | assignOrBreak {Γ name a b} (dst : Ref name b Γ) (wrap : A.Optional a b)
      (value : Term L Γ a) : Stmt A r Γ
  /-- A missing payload can yield a value from the nearest enclosing loop. -/
  | assignOrYield {Γ name a b k} (typed : r = some k) (dst : Ref name b Γ) (wrap : A.Optional a b)
      (value : Term L Γ a) (fallback : Term L Γ k) : Stmt A r Γ
  /-- Fall through only on a normal outcome. -/
  | seq {Γ} (first rest : Stmt A r Γ) : Stmt A r Γ
  /-- Conditional with an explicit else. -/
  | branch {Γ} (test : Term L Γ L.truth) (yes no : Stmt A r Γ) : Stmt A r Γ
  /-- Conditional with no else. -/
  | whenTrue {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- A mutating predicate updates the state even on a false result. -/
  | whenEffect {Γ} (test : A.Op Γ (some L.truth)) (body : Stmt A r Γ) : Stmt A r Γ
  /-- The alternative has no access to bindings of the successful arm. -/
  | branchLet {Γ k Δ} (x : Term L Γ k) (pattern : L.Pattern k Δ)
      (yes : Stmt A r (Δ ++ Γ)) (no : Stmt A r Γ) : Stmt A r Γ
  /-- A pattern and additional short-circuit tests may introduce locals. -/
  | guarded {Γ Δ} (test : Guard L Γ Δ) (yes : Stmt A r (Δ ++ Γ)) (no : Stmt A r Γ) : Stmt A r Γ
  /-- Only a successful pattern introduces bindings in the branch. -/
  | whenLet {Γ k Δ} (x : Term L Γ k) (pattern : L.Pattern k Δ)
      (body : Stmt A r (Δ ++ Γ)) : Stmt A r Γ
  /-- Pre-test loop. -/
  | whileLoop {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- Test a pattern and bind the successful match inside the loop. -/
  | whileMatch {Γ k Δ} (x : Term L Γ k) (pat : L.Pattern k Δ)
      (body : Stmt A r (Δ ++ Γ)) : Stmt A r Γ
  /-- A loop with no guard. -/
  | forever {Γ} (body : Stmt A r Γ) : Stmt A r Γ
  /-- Select the first matching alternative, retaining outer mutations. -/
  | matchOn {Γ k} (subject : Term L Γ k) (arms : Alternatives A r Γ k) : Stmt A r Γ
  /-- A collection is read once before executing its body. -/
  | each {Γ a b} (name : String) (elements : A.Element a b) (collection : Term L Γ a)
      (body : Stmt A r ((name, b) :: Γ)) : Stmt A r Γ
  /-- A sized loop evaluates the bounds once. -/
  | range {Γ} (name : String) (note : Annotation) (lo hi : Term L Γ L.size)
      (body : Stmt A r ((name, L.size) :: Γ)) : Stmt A r Γ
  /-- Bind the value of a range whose body may update enclosing locals. -/
  | bindRange {Γ k} (typed : r = some k) (dest : String) (destNote : Annotation)
      (index : String) (note : Annotation) (lo hi : Term L Γ L.size)
      (body : Stmt A r ((index, L.size) :: Γ)) (fallback : Term L Γ k)
      (tail : Stmt A r ((dest, k) :: Γ)) : Stmt A r Γ
  /-- A value-producing range with a conditional break and an else.
  Its local index goes out of scope before binding the result. -/
  | find {Γ k} (dest index : String) (lo hi : Term L Γ L.size)
      (test : Term L ((index, L.size) :: Γ) L.truth)
      (value : Term L ((index, L.size) :: Γ) k) (fallback : Term L Γ k)
      (tail : Stmt A r ((dest, k) :: Γ)) : Stmt A r Γ

/-- Each alternative binds exactly the variables introduced by its pattern. -/
inductive Alternatives (A : Actions L) (r : Option L.Kind) : L.Scope → L.Kind → Type where
  /-- Exhaustion is a failed match. -/
  | nil {Γ k} : Alternatives A r Γ k
  /-- The body runs only on a successful pattern. -/
  | cons {Γ k Δ} (pattern : L.Pattern k Δ) (body : Stmt A r (Δ ++ Γ))
      (rest : Alternatives A r Γ k) : Alternatives A r Γ k
end

variable {r : Option L.Kind}

mutual

/-- No erasure of argument modes, short-circuits or annotations. -/
def Stmt.erase {Γ : L.Scope} : Stmt A r Γ → Surface.Expr
  | .skip => .skip
  | .requires test body => .requires test.erase body.erase
  | .result _ x => x.erase
  | .resultEffect _ op => A.erase op
  | .exitValue _ x => .leave x.erase
  | .early _ test x tail => .early test.erase x.erase tail.erase
  | .earlyLet _ x p value tail => .early (.isTag x.erase (L.pattern p)) value.erase tail.erase
  | .earlyEffect _ x p op tail => .early (.isTag x.erase (L.pattern p)) (A.erase op) tail.erase
  | .leave _ => .leave .skip
  | .leaveIf _ test tail => .early test.erase .skip tail.erase
  | .discardOrBreak op => .discardOrBreak (A.erase op)
  | .next => .next
  | .recur i => .recur i.erase
  | .indexed _ name note start body =>
    .iterate name (note.apply (L.spell L.size)) start.erase body.erase
  | .stop => .breakWith .skip
  | .yieldValue _ x => .breakWith x.erase
  | @Stmt.bindLoop _ _ _ _ k _ name note body tail =>
    .bind name (note.apply (L.spell k)) (.forever body.erase) tail.erase
  | .loopResult _ body => .forever body.erase
  | @Stmt.bind _ _ _ _ k name note value tail =>
    .bind name (note.apply (L.spell k)) value.erase tail.erase
  | .bindPair left right value _ _ tail => .bindPair left right value.erase tail.erase
  | @Stmt.bindOrReturn _ _ _ _ _ b _ name note _ _ value fallback tail =>
    .bind name (note.apply (L.spell b)) (.orReturn value.erase fallback.erase) tail.erase
  | .unpack name _ _ value fallback tail => .unpack name value.erase fallback.erase tail.erase
  | @Stmt.effect _ _ _ _ k name note op tail =>
    .bind name (note.apply (L.spell k)) (A.erase op) tail.erase
  | .act op => A.erase op
  | @Stmt.assign _ _ _ _ name _ _ value => .assign name value.erase
  | @Stmt.assignOrReturn _ _ _ _ name _ _ _ _ _ _ value fallback =>
    .assign name (.orReturn value.erase fallback.erase)
  | @Stmt.assignOrBreak _ _ _ _ name _ _ _ _ value => .assign name (.orBreak value.erase .skip)
  | @Stmt.assignOrYield _ _ _ _ name _ _ _ _ _ _ value fallback =>
    .assign name (.orBreak value.erase fallback.erase)
  | .seq first rest => .sequence first.erase rest.erase
  | .branch test yes no => .branch test.erase yes.erase no.erase
  | .whenTrue test body => .branch test.erase body.erase .skip
  | .whenEffect test body => .branch (A.erase test) body.erase .skip
  | .branchLet x p yes no => .branch (.isTag x.erase (L.pattern p)) yes.erase no.erase
  | .guarded test yes no => .branch test.erase yes.erase no.erase
  | .whenLet x p body => .branch (.isTag x.erase (L.pattern p)) body.erase .skip
  | .whileLoop test body => .whileLoop test.erase body.erase
  | .whileMatch x pat body => .whileLoop (.isTag x.erase (L.pattern pat)) body.erase
  | .forever body => .forever body.erase
  | .matchOn x arms => .casesOf x.erase arms.erase
  | .each name _ xs body => .forEach name xs.erase body.erase
  | .range name note lo hi body =>
    .rangeLoop name (note.apply (L.spell L.size)) lo.erase hi.erase body.erase
  | @Stmt.bindRange _ _ _ _ k _ dest destNote index note lo hi body fallback tail =>
    .bind dest (destNote.apply (L.spell k)) (.loopElse
      (.rangeLoop index (note.apply (L.spell L.size)) lo.erase hi.erase body.erase)
      fallback.erase) tail.erase
  | .find dest index lo hi test value fallback tail =>
    .bind dest none (.loopElse (.rangeLoop index none lo.erase hi.erase
      (.branch test.erase (.breakWith value.erase) .skip)) fallback.erase) tail.erase

/-- Keep the pattern order and spelling even when locally redundant. -/
def Alternatives.erase {Γ : L.Scope} {k : L.Kind} : Alternatives A r Γ k → Surface.Arms
  | .nil => .nil
  | .cons pat body rest => .cons (L.pattern pat) body.erase rest.erase
end

end Blood.Prove.Source.Typed.Control
