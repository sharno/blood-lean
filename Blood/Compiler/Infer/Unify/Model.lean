import Blood.Compiler.Infer.Bind.Model
import Blood.Compiler.Infer.Union.Effects
import Blood.Compiler.Types.Checking

/-! The two mutable arguments of infer_unify_go have different lifetimes.
The inference state escapes the call even on failure, while the table of
completed pairs is private to one top-level transaction. -/
namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- Only the row identity supplied by blood.row_at is observed. -/
abbrev Signatures := Types.Path → Option Nat

/-- One comparison in one body. -/
structure Goal where
  /-- Interned type nodes. -/
  nodes : List Ty
  /-- Environment for the nominal comparisons. -/
  sigs : Signatures
  /-- Expected type. -/
  left : TypeId
  /-- Supplied type. -/
  right : TypeId
  /-- Comparison policy. -/
  rel : Types.Rel

/-- A completed comparison is keyed by both endpoints, in order. -/
structure Pair where
  /-- Expected head. -/
  left : TypeId
  /-- Supplied head. -/
  right : TypeId
deriving DecidableEq, Repr

/-- The Set is represented by its members. No iteration order is observed. -/
structure Memo where
  /-- Number of comparisons still allowed without consulting the set. -/
  remaining : Nat
  /-- Pairs that completed successfully. -/
  solved : List Pair
deriving DecidableEq, Repr

/-- The field defaults in InferPairs. -/
def Memo.fresh : Memo := ⟨16, []⟩

/-- Effects of a recursive call before the surrounding transaction ends. -/
structure Result where
  /-- Failure does not itself rewind the journal. -/
  answer : Except UnifyErr Unit
  /-- Updated slots, ranks, marks and scratch. -/
  state : State
  /-- Completed subproblems are available to later siblings. -/
  memo : Memo

/-- The recursive computation may be unknown if an interpreter runs out
of steps. That is distinct from an ordinary rejected comparison. -/
abbrev Go := State → Memo → Goal → Option Result

/-- Change only the columns governed by a mark. -/
def replace (s : State) (t : Table) : State := { s with arena.table := t }

/-- Start the child with the new mark already visible to path compression. -/
def enter (s : State) : State := replace s s.arena.table.beginTx

/-- The observable outcome of a well-journaled transaction. On failure,
the diagnostic and scratch come from the failing call, the arena from entry. -/
def settle (s : State) (out : Result) : Response :=
  match out.answer with
  | .ok () => (.ok (), replace out.state out.state.arena.table.close)
  | .error e => (.error e, ⟨s.arena, out.state.scratch⟩)

/-- Reflexive equations do not even allocate a mark. -/
def transaction (go : Go) (s : State) (g : Goal) : Option Response :=
  if g.left = g.right then some (.ok (), s)
  else (go (enter s) .fresh g).map (settle s)

/-- The call may have done arbitrarily many trailed writes. The bound
is local to the computation and does not restrict the size of the caller. -/
def Journaled (go : Go) (s : State) (g : Goal) : Prop :=
  ∀ {out}, go (enter s) .fresh g = some out → ∃ n, Arena.Edits (enter s).arena out.state.arena n

variable {s post : State} {go : Go} {g : Goal} {e : UnifyErr}

theorem failure (ran : transaction go s g = some (.error e, post)) :
    post.arena = s.arena ∧ ∃ out, go (enter s) .fresh g = some out ∧
      out.answer = .error e ∧ post.scratch = out.state.scratch := by
  unfold transaction at ran
  split at ran
  · simp at ran
  obtain ⟨out, call, h⟩ := Option.map_eq_some_iff.mp ran
  cases ans : out.answer <;> simp [settle, ans] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, out, call, ans, rfl⟩

/-- A committed child never consumes the outer caller's rollback point. -/
theorem committed (ok : s.arena.table.Clean) (logged : Journaled go s g)
    (ran : transaction go s g = some (.ok (), post)) :
    Table.Changes s.arena.table post.arena.table ∧
    post.arena.tys = s.arena.tys ∧ post.arena.origins = s.arena.origins := by
  unfold transaction at ran
  split at ran
  · obtain rfl := (Prod.mk.inj (Option.some.inj ran)).2
    exact ⟨.refl _, rfl, rfl⟩
  obtain ⟨out, call, h⟩ := Option.map_eq_some_iff.mp ran
  obtain ⟨_, edits⟩ := logged call
  cases ans : out.answer <;> simp [settle, ans] at h
  subst post
  exact ⟨edits.changes.commit ok, edits.tys, edits.origins⟩

end Blood.Compiler.Infer.Unify
