import Tests.Overlap.Scans
import Blood.Compiler.Overlap.Source.Bridge

namespace Blood.Compiler.Overlap.Tests
open Blood.Surface.Tests
open Blood.Compiler.Overlap.Source

set_option maxRecDepth 65536
set_option maxHeartbeats 450000

/-- The order comes from the complete source file, independently of
the order in which the checked library links dependencies. -/
def procedures : List Surface.Function :=
  [splitStep.erase, reference.erase, referenceAlias.erase, cfgStep.erase,
   (scan .cfg).erase, (places .cfg).erase, birStep.erase, holeEq.erase,
   birHoleStep.erase, cfgHoleStep.erase, (scan .bir).erase, (places .bir).erase]

/-- An independent whole-file scan finds exactly the source of the
executable bodies, including the three versions of the loop. -/
theorem complete :
    (Surface.locations source).bind (List.mapM Tests.read) = some procedures := by
  have pair {s : Surface.Site} {tree : Surface.Function} {tail : List Surface.Site}
      {trees : List Surface.Function} (parsed : Tests.read s = some tree)
      (rest : tail.mapM Tests.read = some trees) :
      (s :: tail).mapM Tests.read = some (tree :: trees) := by
    rw [List.mapM_cons, parsed]
    simp only [Option.bind_eq_bind, Option.bind_some, rest]
    rfl
  rw [inventory, Option.bind_some]
  refine pair split_source (pair reference_source (pair alias_source (pair cfg_step_source ?_)))
  refine pair (scan_source .cfg) (pair (places_source .cfg) (pair bir_step_source ?_))
  refine pair hole_eq_source (pair bir_hole_source (pair cfg_hole_source ?_))
  exact pair (scan_source .bir) (pair (places_source .bir) rfl)

/-- Evaluate the checked CFG routine against an actual pair of slots. -/
theorem cfg_decision (p q : Place) :
    related .cfg (location p) (location q) = some (cfgAlias p q) := by
  rw [related, checked_scans, Prove.Source.Typed.Function.checked_eq (places_source .cfg)]
  exact projected_agreement p q

/-- The optimized comparison agrees all the way from CFG to BIR
whenever the compared projections and root identities correspond. -/
theorem same_decision {rename : Temp → UInt32} {a b : Location .cfg} {p q : Location .bir}
    (same : (a.root = b.root) ↔ (p.root = q.root))
    (left : Lowered rename a.steps p.steps) (right : Lowered rename b.steps q.steps) :
    related .bir p q = related .cfg a b := by
  rw [related, related, checked_scans]
  rw [Prove.Source.Typed.Function.checked_eq (places_source .bir),
      Prove.Source.Typed.Function.checked_eq (places_source .cfg)]
  exact root_agreement same left right

variable {g : Body} {x y : Place}

/-- The source-level classifier returns true on two distinct slots only
where the graph checker enforces that every access to this root is a read. -/
theorem checked_read_only (ok : Verified g) (left : x ∈ g.parameters) (right : y ∈ g.parameters)
    (diff : x ≠ y) (conflict : related .cfg (location x) (location y) = some true) :
    x.root = y.root ∧ ∀ touch ∈ g.touches, touch.place.root = x.root → touch.mode = .read := by
  rw [cfg_decision, Option.some.injEq] at conflict
  exact alias_read_only ok left right diff conflict

/-- One destructive access rules out an alias result between these
slots at *both* source entry points. -/
theorem changes_disjoint {rename : Temp → UInt32} {p q : Location .bir}
    (ok : Verified g) (left : x ∈ g.parameters) (right : y ∈ g.parameters) (diff : x ≠ y)
    {t : Touch} (hit : t ∈ g.touches) (root : t.place.root = x.root) (write : t.mode = .change)
    (same : x.root = y.root ↔ p.root = q.root)
    (a : Lowered rename (location x).steps p.steps)
    (b : Lowered rename (location y).steps q.steps) :
    related .cfg (location x) (location y) = some false ∧ related .bir p q = some false := by
  rw [same_decision (a := location x) (b := location y) same a b, cfg_decision]
  cases h : cfgAlias x y with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have read := (alias_read_only ok left right diff h).2 _ hit root
    rw [write] at read
    contradiction

/-- A changed body cannot inherit the old certificate. -/
example : reference.checked (excerpt source 44 51) (meaning checkedLeaves) ([], [], ()) = none := by
  have bad : reference.reader (excerpt source 44 51) = none := by decide +kernel
  simp [Prove.Source.Typed.Function.checked, bad]

end Blood.Compiler.Overlap.Tests
