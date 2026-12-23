import Blood.Compiler.Calls

/-! Discharge results at the actual leaf exit of a checked call chain. The
evidence at the root includes a concrete, defined source in the original
environment, independently of how many receivers have been projected. -/
namespace Blood.Compiler

/-- A surviving slot belongs to an input rather than a wrapper temporary. -/
theorem parameter_root {b : Body} {p : Place} (member : p ∈ b.parameters) :
    ∃ i, p.root = .local i ∧ i < b.binders.length := by
  obtain ⟨i, bounded, got⟩ := List.mem_flatMap.mp member
  refine ⟨i, ?_, List.mem_range.mp bounded⟩
  dsimp only at got
  split at got
  · obtain rfl := List.mem_singleton.mp got
    rfl
  · obtain ⟨t, _, h⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp got)
    split at h
    · cases h
      assumption
    · contradiction

/-- Actual result locations are defined, including when the lender is
itself obtained from an external input handle. -/
theorem Survives.located {b : Body} {α : Type} {s : Store α} {l : Lender}
    (valid : Survives b s l) (inner : Arguments) (held : Path → Path) (values : Indices) :
    ∃ path, l.location inner held values = some path := by
  cases valid with
  | storage member _ =>
    obtain ⟨i, root, _⟩ := parameter_root (List.mem_filter.mp member).1
    simp [Lender.location, Place.location, root]
  | held member _ =>
    obtain ⟨i, root, _⟩ := parameter_root member
    simp [Lender.location, Place.location, root]

namespace Calls

variable {program : List Decl} {root d : Decl} {loans : List Borrow}
    {outer inner : Arguments} {α : Type} {labels : Place → α}
    {i t : Nat} {block : Block} {st out : Store α}

/-- At the leaf the pending alternatives are precisely the ones extracted
from a successful graph verification. -/
theorem Entered.leaf (entered : Entered program root outer d inner)
    (ok : Checked program root loans) (terminal : d.forward = none) :
    ∃ v : Verified d.body, ∀ src ∈ v.candidates, ∃ dst ∈ loans, SameLoan outer inner dst src := by
  obtain ⟨_, pending, _, same⟩ := entered.preservation ok
  cases pending with
  | leaf _ v => exact ⟨v, same⟩
  | call parsed => rw [terminal] at parsed; contradiction

/-- The underlying raw graph can always execute the next block. -/
theorem Entered.progress (entered : Entered program root outer d inner)
    (ok : Checked program root loans) (terminal : d.forward = none)
    (ran : Arrives d.body runBlock (d.body.start labels) i st) :
    ∃ blk next, d.body.blocks[i]? = some blk ∧ runBlock blk st = some next := by
  obtain ⟨v, _⟩ := entered.leaf ok terminal
  exact v.progress ran

/-- Root-level evidence for an actual component of a leaf return. -/
structure Delivered (root : Decl) (outer inner : Arguments) (loans : List Borrow)
    (src dst : Borrow) : Prop where
  /-- The specific candidate occurs in the checked result set. -/
  candidate : dst ∈ loans
  /-- The outermost origin table includes this lender at the correct output. -/
  reported : ReportsAt root.body src.output dst.lender
  /-- The loan retains its role and location through every activation. -/
  same : SameLoan outer inner dst src
  /-- Both paths are defined and identify one and the same lender. -/
  live : ∀ held values, ∃ p, dst.lender.location outer held values = some p ∧
    src.lender.location inner held values = some p

private theorem deliver (ok : Checked program root loans) {src dst : Borrow}
    (survives : Survives d.body out src.lender) (mem : dst ∈ loans)
    (same : SameLoan outer inner dst src) : Delivered root outer inner loans src dst := by
  refine ⟨mem, ?_, same, ?_⟩
  · rw [← same.1]
    exact ok.reports mem
  · intro held values
    obtain ⟨path, found⟩ := survives.located inner held values
    exact ⟨path, (same.2 held values).trans found, found⟩

/-- On a view return, no wrapper can introduce a dangling temporary,
forget an alternative, or change the loan to a different receiver. -/
theorem Entered.view (entered : Entered program root outer d inner)
    (ok : Checked program root loans) (terminal : d.forward = none)
    (ran : Arrives d.body runBlock (d.body.start labels) i st)
    (found : d.body.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t) {elem : Nat} (result : d.body.types[d.body.result]? = some (.view elem)) :
    d.body.restored out = true ∧
    ∃ l dst, Store.fetch (temp t) out = some (.loan l) ∧ Survives d.body out l ∧
      Delivered root outer inner loans ⟨[], l⟩ dst := by
  obtain ⟨v, lift⟩ := entered.leaf ok terminal
  obtain ⟨l, got, survives, _⟩ := v.view ran found step returned result
  obtain ⟨dst, member, same⟩ := lift _ (v.root_candidate ran found step returned got)
  exact ⟨v.clean ran found step returned, l, dst, got, survives, deliver ok survives member same⟩

/-- Component loans of returned view aggregates get the same guarantee,
with the field or array position preserved through the call stack. -/
theorem Entered.component (entered : Entered program root outer d inner)
    (ok : Checked program root loans) (terminal : d.forward = none)
    (ran : Arrives d.body runBlock (d.body.start labels) i st)
    (found : d.body.blocks[i]? = some block) (step : runBlock block st = some out)
    (returned : block.term = .ret t) {shape : Shape} {fields : List Lender}
    (got : Store.fetch (temp t) out = some (.package shape fields))
    {idx : Nat} {l : Lender} (atIdx : fields[idx]? = some l) :
    Survives d.body out l ∧ ∃ dst, Delivered root outer inner loans ⟨shape.output idx, l⟩ dst := by
  obtain ⟨v, lift⟩ := entered.leaf ok terminal
  obtain ⟨survives, _⟩ := v.component ran found step returned got atIdx
  obtain ⟨dst, member, same⟩ := lift _ (v.part_candidate ran found step returned got atIdx)
  exact ⟨survives, dst, deliver ok survives member same⟩

end Calls
end Blood.Compiler
