import Blood.Scalar.BIR.Scan

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

open Compiler.Machine

variable {k : ABI}

/-- A branch adds the chosen comparison to that successor alone. -/
def Cursor.assume (q : Cursor k) (fact : Fact k) : Cursor k :=
  { q with path := fact :: q.path }

/-- Explore both arms before accepting a branch. -/
def follow (resume : Nat → Cursor k → Bool) (term : Term) (q : Cursor k) : Bool :=
  available term q.tags && match term with
    | .jump pc => resume pc q
    | .ret r => (q.env.word r).isSome
    | .branch i y n =>
      match q.env i with
      | some (.greater a b) =>
        resume y (q.assume (.greater a b)) && resume n (q.assume (.atMost a b))
      | some (.word _) | none => false
    | .trap | .raise .. | .unreachable => false

/-- Check all paths, including the control decisions leading to each
instruction whose precondition must be established. -/
def walk (p : Program) : Nat → Nat → Cursor k → Bool
  | 0, _, _ => false
  | n + 1, pc, q => p.blocks[pc]?.any fun b =>
    (b.code.foldlM (scan p.mode) q).any (follow (walk p n) b.term)

/-- Entry has no facts about the inputs. -/
def Program.guards (p : Program) (k : ABI) (fuel : Nat) : Bool :=
  walk p fuel 0 (⟨p.body.start id, fun _ => none, []⟩ : Cursor k)

variable {c : Recover.Call k} {q : Cursor k} {f : Frame} {n pc : Nat} {p : Program}

/-- Both machines reach the same state, including their stores
and the identity of the first failing check. -/
def Agree (p : Program) (fuel : Nat) (s : State) : Prop :=
  ∃ final, run p fuel s = some final ∧ Machine.run p.body fuel s = some final

theorem Represents.assume {fact : Fact k} (ok : Represents c q f) (yes : fact.holds c) :
    Represents c (q.assume fact) f := ⟨ok.tags, ok.values, ok.known.add yes⟩

/-- The comparison recorded on a symbolic branch is true exactly when
the machine actually selects that branch. -/
theorem follow_correct {term : Term} (ok : Represents c q f)
    (checked : follow (walk p n) term q = true) (fuel : Nat)
    (ih : ∀ {j : Nat} {g : Frame} {s : Cursor k}, Represents c s g →
      walk p n j s = true → Agree p fuel (.live j g)) :
    ∃ st, available term f.store = true ∧ dispatch f term = some st ∧ Agree p fuel st := by
  unfold follow at checked
  rw [Bool.and_eq_true] at checked
  have ready : available term f.store = true := by rw [ok.tags]; exact checked.1
  obtain ⟨_, test⟩ := checked
  cases term with
  | jump dst => exact ⟨_, ready, rfl, ih ok test⟩
  | ret r =>
    refine ⟨.returned (f.memory.reg r) f, ready, rfl, .returned (f.memory.reg r) f, ?_, ?_⟩ <;>
      cases fuel <;> rfl
  | trap | unreachable | raise => contradiction
  | branch i y n =>
    simp only at test
    split at test <;> try contradiction
    rename_i a b lookup
    rw [Bool.and_eq_true] at test
    obtain ⟨x, z, hx, hz, actual⟩ := ok.values.regs i _ lookup
    by_cases gt : x.val > z.val
    · refine ⟨.live y f, ready, ?_, ih (ok.assume (fact := .greater a b) ⟨x, z, hx, hz, gt⟩) test.1⟩
      simp [dispatch, actual, gt]
    · have le : x.val ≤ z.val := Nat.le_of_not_gt gt
      refine ⟨.live n f, ready, ?_, ih (ok.assume (fact := .atMost a b) ⟨x, z, hx, hz, le⟩) test.2⟩
      simp [dispatch, actual, gt]

/-- No execution on the admitted input domain can encounter a failed
required guard. Runtime traps are preserved even before a later guard. -/
theorem walk_correct (mode : p.mode = c.mode) (ok : Represents c q f)
    (checked : walk p n pc q = true) (fuel : Nat) :
    Agree p fuel (.live pc f) := by
  induction n generalizing pc q f fuel with
  | zero => contradiction
  | succ n ih =>
    cases fuel with
    | zero => exact ⟨_, rfl, rfl⟩
    | succ fuel =>
      simp only [walk, Option.any_eq_true] at checked
      obtain ⟨b, found, out, seen, test⟩ := checked
      rw [mode] at seen
      obtain ⟨result, ran, ref, post⟩ := scan_correct ok seen
      have orig : p.body.blocks[pc]? = some b.reference := by
        simp [Program.body, List.getElem?_map, found]
      unfold Agree
      simp only [run, Machine.run, next, Machine.step, found, orig,
        Option.bind_eq_bind, Option.bind_some, Block.reference, ran, ref]
      cases result with
      | error t =>
        refine ⟨.trapped t, ?_, ?_⟩ <;> cases fuel <;> rfl
      | ok g =>
        obtain ⟨st, ready, branch, final, left, right⟩ :=
          follow_correct post test fuel (fun related walked => ih related walked fuel)
        exact ⟨final, by simpa [ready, branch] using left, by simpa [ready, branch] using right⟩

/-- All finite observations coincide, including those that stop before
an optimized operation or before the end of a branch. -/
theorem Program.correct (checked : p.guards k n = true) (args : Inputs k) (outside fuel : Nat) :
    Agree p fuel (start p.body (memory k args outside)) := by
  let c : Recover.Call k := ⟨p.mode, args, outside⟩
  exact walk_correct (c := c) (q := ⟨p.body.start id, fun _ => none, []⟩) (pc := 0) (n := n)
    (f := ⟨p.body.start id, c.initial⟩) rfl
    ⟨rfl, Recover.initial_holds c, by simp [Known]⟩ checked fuel

end Blood.Scalar.BIR
