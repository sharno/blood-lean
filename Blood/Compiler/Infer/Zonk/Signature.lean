import Blood.Compiler.Infer.Zonk.Batch
import Blood.Compiler.Infer.Intern.Checker.Types

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)
open Intern (Attached Hash borrow)
open Intern.Checker (Cache Verdict aggregate)

variable {σ : Type} {hash : Hash} {ns : List Ty} {row : Ty}
  {ix : Cache σ} {s p : State (Cache σ)} {x y : TypeId} {flags : List Bool}
  {e : Unsupported}

/-- Only aggregate size checking remains abstract. It can modify the
layout cache on either exit, but never the IR index or type table. -/
abbrev Layout (σ : Type) := List Ty → σ → Ty → Verdict × σ

variable {layout : Layout σ}

/-- Non-aggregates return before touching any layout cache. -/
def sizeCheck (layout : Layout σ) (ns : List Ty) (rest : σ) (row : Ty) : Verdict × σ :=
  if aggregate row then layout ns rest row else (.ok (), rest)

/-- Count, representation size, and finally the actual borrowed IR
interner. Even a known duplicate must pass both guards. -/
def issue (hash : Hash) (layout : Layout σ) : Interner (Cache σ) := fun ns ix row => do
  if 2^32 ≤ ns.length then return (.error .malformed, ns, ix)
  let (status, rest) := sizeCheck layout ns ix.rest row
  match status with
  | .error err => return (.error err, ns, ⟨ix.inner, rest⟩)
  | .ok () =>
    let out ← borrow hash ns ix.inner row
    return (.ok out.id, out.nodes, ⟨out.index, rest⟩)

theorem publication {out : Intern.Result} (space : ns.length < 2^32)
    (good : Intern.Correct hash ns row out) : Publication ns row (.ok out.id) out.nodes := by
  obtain ⟨id, after, storage⟩ := out
  have eq := good.result
  rw [Intern.expected] at eq
  split at eq
  next hit =>
    cases eq
    exact .hit (Intern.linear_hit hit)
  next =>
    cases eq
    exact .added space

/-- This provider works for any stable hash, including the constant
hash, and any total aggregate checker. It cannot synthesize IDs. -/
def signature (hash : Hash) (layout : Layout σ) : Provider (Cache σ) where
  emit := issue hash layout
  valid ns ix := Attached hash ns ix.inner
  run := by
    intro ns ix row ready _ _ _
    by_cases space : ns.length < 2^32
    · have small := Nat.not_le.mpr space
      generalize sized : sizeCheck layout ns ix.rest row = checked
      obtain ⟨status, rest⟩ := checked
      cases status with
      | error e =>
        exact ⟨.error e, ns, ⟨ix.inner, rest⟩, by simp [issue, small, sized], ready, .refused e⟩
      | ok =>
        obtain ⟨out, found, proof⟩ := Intern.borrow_correct space ready row
        exact ⟨.ok out.id, out.nodes, ⟨out.index, rest⟩, by simp [issue, small, sized, found],
          proof.ready, publication space proof⟩
    · exact ⟨.error .malformed, ns, ix, by simp [issue, Nat.le_of_not_lt space],
        ready, .refused _⟩

/-- With one spare slot per original key, the count guard never
rejects. Any signature failure therefore identifies a specific failed
aggregate layout check with its actual cache update. -/
theorem Refused.aggregate_error (valid : Usable (signature hash layout) s)
    (capacity : 2 * s.nodes.length ≤ 2^32) (bad : Refused valid.context p e) :
    ∃ rest row, aggregate row = true ∧ RefersTo p.nodes row ∧
      layout p.nodes rest row = (.error e, p.index.rest) := by
  have enough := Nat.not_le.mpr (Nat.lt_of_lt_of_le bad.room capacity)
  obtain ⟨before, row, _, _, scope, run⟩ := bad.request
  change issue hash layout p.nodes before row = _ at run
  rw [issue, ite_eq_right enough] at run
  cases size : sizeCheck layout p.nodes before.rest row with
  | mk status rest =>
    rw [size] at run
    cases status with
    | ok =>
      cases h : borrow hash p.nodes before.inner row <;> simp [h] at run
    | error reason =>
      have eq : (.error reason, p.nodes, Cache.mk before.inner rest) =
          ((.error e : Except Unsupported TypeId), p.nodes, p.index) := Option.some.inj run
      obtain ⟨same, _, post⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
      cases same
      rw [← post]
      unfold sizeCheck at size
      split at size
      next agg => exact ⟨_, _, agg, scope, size⟩
      next => cases size

end Blood.Compiler.Infer.Zonk
