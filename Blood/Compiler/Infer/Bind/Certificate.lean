import Blood.Compiler.Infer.Bind.Source.Contract
import Blood.Compiler.Infer.Resolve.Certificate

namespace Blood.Compiler.Infer

/-- The rank invariant is a statement only about representatives.
Count class members independently from the ranks in the snapshot. -/
def checkRanks (a : Arena) : Bool :=
  let rows := a.table.rows
  decide (rows.ranks.length = rows.slots.length) &&
    decide (rows.slots.length < 2^64) &&
    (List.range rows.slots.length).all fun i =>
      !(rows.slots[i]?.any Slot.terminal) ||
        rows.ranks[i]?.any fun k => decide (2^k.toNat ≤ population rows.slots ⟨i⟩)

theorem checkRanks_iff {a : Arena} : checkRanks a = true ↔ Ranked a := by
  simp only [checkRanks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨aligned, size⟩, all⟩
    refine ⟨aligned, size, ?_⟩
    intro v k root hit
    rcases all v.index root.valid with notRoot | count
    · have yes : a.table.rows.slots[v.index]?.any Slot.terminal = true :=
        (Option.any_eq_true _ _).mpr root
      rw [yes] at notRoot
      contradiction
    · simpa [hit] using count
  · intro ranks
    refine ⟨⟨ranks.aligned, ranks.size⟩, ?_⟩
    intro i inside
    cases h : a.table.rows.slots[i]?.any Slot.terminal with
    | false => exact .inl rfl
    | true =>
      have existsRank : i < a.table.rows.ranks.length := by rw [ranks.aligned]; exact inside
      have hit := List.getElem?_eq_getElem existsRank
      exact .inr ((Option.any_eq_true _ _).mpr ⟨_, hit,
        decide_eq_true (ranks.mass (v := ⟨i⟩) ((Option.any_eq_true _ _).mp h) hit)⟩)

/-- Certify the normal-call preconditions from the physical columns. -/
def certify (nodes : List Ty) (s : Occurs.State) : Bool :=
  let a := s.arena
  let scratch := s.scratch
  checks nodes a && checkRanks a &&
    scratch.seen.all (fun x => decide (x.toNat ≤ scratch.gen.toNat)) &&
    decide (nodes.length + a.table.rows.slots.length < 2^64) &&
    decide (1 + Occurs.edges nodes < 2^64) &&
    (a.table.marks.isEmpty || decide (a.table.undo.length + 2 < 2^64))

theorem certify_iff {nodes : List Ty} {s : Occurs.State} :
    certify nodes s = true ↔ Solver.Valid nodes s := by
  simp only [certify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, checks_iff, checkRanks_iff,
    Bool.or_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨ready, ranks⟩, stamps⟩, hops⟩, work⟩, room⟩
    exact ⟨ready, ranks, stamps, ⟨hops, work⟩, fun active => room.resolve_left active⟩
  · intro ok
    exact ⟨⟨⟨⟨⟨ok.ready, ok.ranked⟩, ok.stamps⟩, ok.room.hops⟩, ok.room.queue⟩,
      Decidable.or_iff_not_imp_left.mpr ok.space⟩

/-- Validity of the requested variable is separate from table validity.
Only a free variable is a legal left side for the semantic binding law. -/
def isFree (a : Arena) (v : Var) : Bool :=
  decide (v.index < a.table.rows.slots.length) &&
    a.table.rows.slots[(a.lookup v).1.index]?.any fun
      | .unbound .. => true
      | .link _ | .bound _ => false

theorem free_of_check {nodes : List Ty} {a : Arena} {v : Var} (valid : Ready nodes a)
    (checked : isFree a v = true) : ∃ r k, Free a v r k := by
  obtain ⟨small, ok⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨xs, r, chain⟩ := valid.forest v (of_decide_eq_true small)
  have eq : (a.lookup v).1 = r := Table.lookup chain
  rw [eq] at ok
  obtain ⟨slot, hit, kind⟩ := (Option.any_eq_true _ _).mp ok
  cases slot with
  | unbound o k => exact ⟨r, k, xs, o, chain, hit⟩
  | link | bound => contradiction

end Blood.Compiler.Infer
