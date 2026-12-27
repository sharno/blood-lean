import Blood.Compiler.Ownership.Transfer

namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}
variable {kind : Intrinsic} {args : List Arg} {op : Op}

instance (v : Cell α) : Decidable (Anchor v) := by
  cases v with
  | owner id => exact isTrue (.owner id)
  | bits => exact isTrue .bits
  | hole | loan | «package» => exact isFalse (by nofun)

/-- A direct lend names storage itself. It cannot use the address of
a transient loan as though it were the original lender. Slicing a view
instead propagates the original lender in the store operation. -/
def anchors (s : Store α) : Intrinsic → List Arg → Bool
  | .lend, [.site site] => (s.lookup site.place).any fun v => decide (Anchor v)
  | .lend, _ | .len, _ | .slice, _ | .borrow, _ | .regionSlice, _ |
    .unwindBegin, _ | .unwindEnd, _ | .releaseText, _ => true

/-- This guard is used to check a graph. The original store
operations remain independent of the proof and the summaries. -/
def admissible (s : Store α) : Op → Bool
  | .intrinsic _ op args => anchors s op args
  | .read .. | .fill .. | .scopeEnd _ | .pure .. | .call .. | .make .. |
    .enter _ | .leave _ | .bind .. | .closure .. | .invoke .. => true

theorem Safe.primitive (safe : Safe b s) (permit : anchors s kind args = true)
    (ok : Store.primitive s kind args = some v) : Valid b s v := by
  unfold Store.primitive at ok
  split at ok
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [anchors, Option.any_eq_true, decide_eq_true_eq] at permit
    obtain ⟨_, hit, live⟩ := permit
    exact .loan (.direct hit live)
  · split at ok <;> cases ok <;> exact .bits
  · split at ok
    · split at ok
      · rename_i id hit
        cases ok
        exact .loan (.direct (Option.filter_eq_some_iff.mp hit).1 (.owner id))
      · rename_i source hit
        cases ok
        exact safe.fetch hit
      all_goals contradiction
    · contradiction
  all_goals contradiction

/-- Preservation for a single raw instruction. It applies to all
states satisfying the loan invariant, not just generated examples. -/
theorem Safe.execute (safe : Safe b s) (permit : admissible s op = true)
    (ok : Compiler.execute op s = some t) : Safe b t := by
  unfold Compiler.execute at ok
  split at ok
  case isFalse => contradiction
  cases op with
  | read => exact safe.read ok
  | fill => exact safe.move ok
  | scopeEnd => exact safe.scope ok
  | make dst shape parts =>
    obtain ⟨sources, gather, put⟩ := Option.bind_eq_some_iff.mp ok
    exact safe.put (v := .package shape sources) (fun lender mem => safe.gather gather lender mem) put
  | pure =>
    rw [Compiler.transfer] at ok
    split at ok
    · exact safe.put .bits ok
    · contradiction
  | intrinsic =>
    obtain ⟨_, created, put⟩ := Option.bind_eq_some_iff.mp ok
    exact safe.put (safe.primitive permit created) put
  | call | bind | closure | invoke | enter | leave => contradiction

end Blood.Compiler.Ownership
