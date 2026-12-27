import Tests.Infer.Fresh.Source
import Blood.Compiler.Infer.Fresh.Correct

namespace Blood.Compiler.Infer.Tests.Allocation
open Fresh.Source
open Occurs (State)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

/-- No import is invoked by a column lookup. -/
abbrev reads := meaning Unit (fun o => some o.site)

/-- Read the name allocated at the variable's original index. -/
def originalType (s : State) (v : Var) : Option TypeId :=
  tyOf.checked nameLookup reads (s, v, ())

/-- Read the original source location and expectation. -/
def originalOrigin (s : State) (v : Var) : Option Origin :=
  originOf.checked sourceLookup reads (s, v, ())

variable {s : State} {v : Var} {nodes : List Ty}

theorem type_eq (s : State) (fits : v.index < 2^32) :
    originalType s v = s.arena.tys[v.index]? := by
  rw [originalType, Function.checked_eq (fn := tyOf) name_source]
  change ((if v.index < 2^32 then some v.index else none).bind fun i => s.arena.tys[i]?) = _
  rw [ite_eq_left fits]
  rfl

theorem origin_eq (s : State) (fits : v.index < 2^32) :
    originalOrigin s v = s.arena.origins[v.index]? := by
  rw [originalOrigin, Function.checked_eq (fn := originOf) origin_source]
  change ((if v.index < 2^32 then some v.index else none).bind fun i => s.arena.origins[i]?) = _
  rw [ite_eq_left fits]
  rfl

/-- Both parsed methods are total for every allocated variable, even
after its representative is changed or assigned a type. -/
theorem lookup_total (valid : Fresh.Valid nodes s) (size : nodes.length ≤ 2^32)
    (inside : v.index < s.arena.table.rows.slots.length) :
    ∃ t o, originalType s v = some t ∧ nodes[t.index]? = some (.infer v.index) ∧
      originalOrigin s v = some o := by
  have fits := Nat.lt_of_lt_of_le inside (Nat.le_trans (Fresh.count valid.ready) size)
  obtain ⟨t, hit, back⟩ := valid.ready.canonical v inside
  rw [type_eq s fits, origin_eq s fits]
  rw [← valid.aligned.origins] at inside
  exact ⟨t, _, hit, back, List.getElem?_eq_getElem inside⟩

/-- The two lookups keep their values across all checked solver edits. -/
theorem kept {b : State} {n : Nat} (fits : v.index < 2^32) (edits : s.arena.Edits b.arena n) :
    originalType b v = originalType s v ∧ originalOrigin b v = originalOrigin s v := by
  rw [type_eq s fits, type_eq b fits, origin_eq s fits, origin_eq b fits, edits.tys, edits.origins]
  exact ⟨rfl, rfl⟩

end Blood.Compiler.Infer.Tests.Allocation
