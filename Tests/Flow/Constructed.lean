import Tests.Flow.Linked
import Tests.Signature.Discovery
import Blood.Compiler.Own.Flow.Address

namespace Blood.Compiler.Own.Flow.Tests
open Overlap (Key)
open Surface.Tests
open Prove.Source.Typed.Control (Routine)

set_option maxRecDepth 65536
set_option maxHeartbeats 7000000
open Own.Tests.Construction (construct)
open Raw.Source (Sized)

variable {d : Domains} {requests : List Address} {input : UInt32} {xs : List Key}

/-- The source returns exactly one of these two origin records. -/
structure Exact (out : Option Signature.Sources.Origin) (kind : LoanKind) (input : UInt32) (xs : List Key)
    (forward : Prop) : Prop where
  /-- A forwarded reference is possible only for a view. -/
  held : out = some (.held ⟨input.toNat, xs⟩) ↔ kind = .view ∧ forward
  /-- Exclusive loans, missing paths and non-forwarding views use storage. -/
  storage : out = some (.storage ⟨input.toNat, xs⟩) ↔ kind = .mut ∨ ¬forward

theorem source_exact (ok : Ready d.tree) (kind : LoanKind) (input : UInt32)
    (xs : List Key) (access : Access) :
    Exact (sourceOf d kind input xs access) kind input xs (Forwards d input xs access) := by
  rw [source_eq]
  obtain ⟨kept, borrowed⟩ := origin_exact ok kind input xs access
  cases result : origin d kind input xs access with
  | none =>
    rw [result] at kept borrowed
    constructor <;> simp_all
  | some origin =>
    rw [result] at kept borrowed
    cases origin <;> constructor <;> simp_all [Signature.Sources.embed]

/-- A missing key has the storage result, even if a reference is
present on some shorter prefix in the same tree. -/
theorem missing (ok : Ready d.tree) (miss : locate d.tree input.toNat xs = none)
    (kind : LoanKind) (access : Access) :
    sourceOf d kind input xs access = some (.storage ⟨input.toNat, xs⟩) := by
  apply (source_exact ok kind input xs access).storage.mpr
  right
  rintro ⟨i, p, read, same, _⟩
  have found := (stored_param (i := i) ok).mpr ⟨p, read, same⟩
  rw [miss] at found
  contradiction

/-- Source-level interning followed by the source-level signature query.
The path table, edge map, parent links and classifications are computed
from the requested addresses and the supplied classification function. -/
def fromRequests (requests : List Address) (classify : Address → Handle)
    (kind : LoanKind) (input : UInt32) (xs : List Key) (access : Access) :=
  (construct requests).bind fun s => sourceOf (label s classify) kind input xs access

theorem constructed {n : Nat} (sizes : ∀ a ∈ requests, Sized a.root)
    (room : 1 + 2 * Intern.cost requests < 2^32)
    (atIndex : requests[n]? = some ⟨.local input.toNat, xs⟩)
    (classify : Address → Handle) (kind : LoanKind) (access : Access) :
    Exact (fromRequests requests classify kind input xs access) kind input xs
      (Reaches classify ⟨.local input.toNat, xs⟩ access) := by
  obtain ⟨s, run, aligned, _, ordered, _, complete, _⟩ := Own.Tests.Construction.batch sizes room
  have ok : Ready s := ⟨aligned, complete.well.index, ordered⟩
  obtain ⟨i, _, hit⟩ := complete.answer atIndex
  have found : locate s input.toNat xs = some i := (ok.locate_exact _ _).mpr hit
  rw [fromRequests, run, Option.bind_some, ← forwards_eq ok found classify]
  exact source_exact ok kind input xs access

/-- Feeding this checked answer to the checked merger preserves its
class-specific obligations even in the presence of earlier origins. -/
theorem publish (ok : Ready d.tree) (kind : LoanKind) (input : UInt32) (xs : List Key)
    (access : Access) (old : List Signature.Sources.Origin) (fixed : Signature.Sources.normalize old = old)
    (room : old.length + 1 < 2^64) :
    ∃ origin row, sourceOf d kind input xs access = some origin ∧
      Signature.Tests.addOrigin old origin = some row ∧
      ∀ x ∈ old ++ [origin], Signature.Sources.Preserved (Signature.Sources.Groups.collect row) x := by
  have exactness := source_exact ok kind input xs access
  have total : ∃ x, sourceOf d kind input xs access = some x := by
    by_cases h : kind = .view ∧ Forwards d input xs access
    · exact ⟨_, exactness.held.mpr h⟩
    · exact ⟨_, exactness.storage.mpr (by cases kind <;> simp_all)⟩
  obtain ⟨x, found⟩ := total
  exact ⟨x, _, found, Signature.Tests.add_origin_eq Signature.Vector.replay_sorts old x room fixed,
    fun _ mem => Signature.Sources.preserved mem⟩

end Blood.Compiler.Own.Flow.Tests
