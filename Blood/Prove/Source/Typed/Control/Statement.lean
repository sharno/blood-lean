import Blood.Prove.Source.Typed.Control.Loop

namespace Blood.Prove.Source.Typed.Control

/-- Operations beyond pure evaluation: a command may update its
typed environment, optionally producing a fresh let-bound value. -/
structure Actions (L : Language) where
  /-- An effect either names a result kind or returns unit. -/
  Op : L.Scope → Option L.Kind → Type
  /-- Keep the syntax of each operation and its arguments. -/
  erase : {Γ : L.Scope} → {k : Option L.Kind} → Op Γ k → Surface.Expr

/-- A pure local algorithm has no external mutations. -/
abbrev pureActions (L : Language) : Actions L where
  Op := fun _ _ => Empty
  erase := Empty.elim

variable {L : Language} {A : Actions L}

/-- Procedure calls have a unit result. -/
abbrev Output {K : Type} (V : K → Type) : Option K → Type
  | none => Unit
  | some k => V k

/-- Local variables are interpreted by the same language as imports. -/
structure Runtime (A : Actions L) extends Meaning L where
  /-- An operation reads the caller's environment and supplies all
  updates together with any returned value. -/
  act : {Γ : L.Scope} → {k : Option L.Kind} → A.Op Γ k → Environment Value Γ →
      Option (Output Value k × Environment Value Γ)

/-- Give pure locals the ordinary interpretation of their expressions. -/
abbrev localOnly (M : Meaning L) : Runtime (pureActions L) where
  toMeaning := M
  act := Empty.elim

/-- A typed statement. The result kind is separate from local kinds
so a return propagates out of all nested loops. -/
inductive Stmt (A : Actions L) (r : Option L.Kind) : L.Scope → Type where
  /-- A lexical block with no further statements. -/
  | skip {Γ} : Stmt A r Γ
  /-- Execute a body under its declared precondition. -/
  | requires {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- Final expression of a value-returning routine. -/
  | result {Γ k} (typed : r = some k) (value : Term L Γ k) : Stmt A r Γ
  /-- An explicit return, including one in the final conditional of a loop. -/
  | exitValue {Γ k} (typed : r = some k) (value : Term L Γ k) : Stmt A r Γ
  /-- Conditional return in a value-returning routine. -/
  | early {Γ k} (typed : r = some k) (test : Term L Γ L.truth) (value : Term L Γ k)
      (tail : Stmt A r Γ) : Stmt A r Γ
  /-- Return from a procedure. -/
  | leave {Γ} (typed : r = none) : Stmt A r Γ
  /-- Conditional return from a procedure. -/
  | leaveIf {Γ} (typed : r = none) (test : Term L Γ L.truth) (tail : Stmt A r Γ) : Stmt A r Γ
  /-- Stop the nearest loop when the discarded optional payload is absent.
  The operation reports presence, without exposing a payload. -/
  | discardOrBreak {Γ} (op : A.Op Γ (some L.truth)) : Stmt A r Γ
  /-- Skip an iteration. -/
  | next {Γ} : Stmt A r Γ
  /-- Bind an immutable expression's result. -/
  | bind {Γ k} (name : String) (note : Annotation) (value : Term L Γ k)
      (tail : Stmt A r ((name, k) :: Γ)) : Stmt A r Γ
  /-- Bind a mutating operation's result. -/
  | effect {Γ k} (name : String) (note : Annotation) (op : A.Op Γ (some k))
      (tail : Stmt A r ((name, k) :: Γ)) : Stmt A r Γ
  /-- Side effect without a result. -/
  | act {Γ} (op : A.Op Γ none) : Stmt A r Γ
  /-- Assign an expression to a resolved local. -/
  | assign {Γ name k} (dst : Ref name k Γ) (value : Term L Γ k) : Stmt A r Γ
  /-- Fall through only on a normal outcome. -/
  | seq {Γ} (first rest : Stmt A r Γ) : Stmt A r Γ
  /-- Conditional with an explicit else. -/
  | branch {Γ} (test : Term L Γ L.truth) (yes no : Stmt A r Γ) : Stmt A r Γ
  /-- Conditional with no else. -/
  | whenTrue {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- Pre-test loop. -/
  | whileLoop {Γ} (test : Term L Γ L.truth) (body : Stmt A r Γ) : Stmt A r Γ
  /-- A loop with no guard. -/
  | forever {Γ} (body : Stmt A r Γ) : Stmt A r Γ
  /-- A sized loop evaluates the bounds once. -/
  | range {Γ} (name : String) (note : Annotation) (lo hi : Term L Γ L.size)
      (body : Stmt A r ((name, L.size) :: Γ)) : Stmt A r Γ
  /-- A value-producing range with a conditional break and an else.
  Its local index goes out of scope before binding the result. -/
  | find {Γ k} (dest index : String) (lo hi : Term L Γ L.size)
      (test : Term L ((index, L.size) :: Γ) L.truth)
      (value : Term L ((index, L.size) :: Γ) k) (fallback : Term L Γ k)
      (tail : Stmt A r ((dest, k) :: Γ)) : Stmt A r Γ

variable {r : Option L.Kind}

/-- No erasure of argument modes, short-circuits or annotations. -/
def Stmt.erase {Γ : L.Scope} : Stmt A r Γ → Surface.Expr
  | .skip => .skip
  | .requires test body => .requires test.erase body.erase
  | .result _ x => x.erase
  | .exitValue _ x => .leave x.erase
  | .early _ test x tail => .early test.erase x.erase tail.erase
  | .leave _ => .leave .skip
  | .leaveIf _ test tail => .early test.erase .skip tail.erase
  | .discardOrBreak op => .discardOrBreak (A.erase op)
  | .next => .next
  | @bind _ _ _ _ k name note value tail =>
    .bind name (note.apply (L.spell k)) value.erase tail.erase
  | @effect _ _ _ _ k name note op tail =>
    .bind name (note.apply (L.spell k)) (A.erase op) tail.erase
  | .act op => A.erase op
  | @assign _ _ _ _ name _ _ value => .assign name value.erase
  | .seq first rest => .sequence first.erase rest.erase
  | .branch test yes no => .branch test.erase yes.erase no.erase
  | .whenTrue test body => .branch test.erase body.erase .skip
  | .whileLoop test body => .whileLoop test.erase body.erase
  | .forever body => .forever body.erase
  | .range name note lo hi body =>
    .rangeLoop name (note.apply (L.spell L.size)) lo.erase hi.erase body.erase
  | .find dest index lo hi test value fallback tail =>
    .bind dest none (.loopElse (.rangeLoop index none lo.erase hi.erase
      (.branch test.erase (.breakWith value.erase) .skip)) fallback.erase) tail.erase

end Blood.Prove.Source.Typed.Control
