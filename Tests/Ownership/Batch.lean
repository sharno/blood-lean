import Blood.Compiler.Ownership.Safety
import Blood.Compiler.BIR.Wire.Rows
import Tests.Ownership.Examples

namespace Blood.Compiler.Ownership.Tests.Batch
open Blood.Compiler.BIR.Wire

/-- The schedule belongs to the specification, separately from the
compiler's graph, resource and lender tables. -/
def contracts : List (String × Duties) :=
  [("report", one), ("fallible", one), ("relay", one), ("bundle", one),
   ("choose", pair), ("drain", one), ("swap", one), ("deliver", deal),
   ("direct", immediate)]

/-- Native compiler rows in the order the test requested them. -/
abbrev Rows := List (String × ResourceProc)

private def accepts (program : List ResourceProc) (spec : String × Duties)
    (actual : String × ResourceProc) : Bool :=
  actual.1 == spec.1 && (verify (.linked program actual.2) spec.2 350).isSome

/-- Verify the destructor and match every client with its own schedule. -/
def validate : Rows → Bool
  | [] => false
  | (name, d) :: rows =>
    name == "finish" && Cleanup.consumer d &&
      Layout.aligned (accepts (d :: rows.map Prod.snd)) contracts rows

/-- Evidence binds the actual client declaration and its name to the
full same-revision program. All reachable prefixes enjoy the joint
invariant, including every visit to a loop backedge. -/
structure Certified (rows : Rows) : Prop where
  /-- The shared destructor comes first and consumes its argument. -/
  first : ∃ d, rows.head? = some ("finish", d) ∧ Cleanup.consumer d = true
  /-- No missing or extra rows. -/
  size : rows.length = contracts.length + 1
  /-- Every requested caller has a certificate for the right schedule. -/
  client : ∀ {i name duty}, contracts[i]? = some (name, duty) →
    ∃ p, rows[i + 1]? = some (name, p) ∧
      ∀ {trace pc j s}, Reached (.linked (rows.map Prod.snd) p) trace pc j s →
        Sound (.linked (rows.map Prod.snd) p) duty trace pc j s

theorem certified {rows : Rows} (ok : validate rows = true) : Certified rows := by
  match rows with
  | [] => contradiction
  | (name, d) :: clients =>
    simp only [validate, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨rfl, destructor⟩, checked⟩ := ok
    refine ⟨⟨d, rfl, destructor⟩, congrArg Nat.succ (Layout.aligned_length checked).symm, ?_⟩
    intro i name duty listed
    obtain ⟨⟨n, p⟩, found, accepted⟩ := Layout.aligned_get checked listed
    simp only [accepts, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at accepted
    obtain ⟨rfl, v, _⟩ := accepted
    exact ⟨p, found, fun reached => v.sound reached⟩

end Blood.Compiler.Ownership.Tests.Batch
