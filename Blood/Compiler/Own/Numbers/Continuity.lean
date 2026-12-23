import Blood.Compiler.Own.Numbers.Access
import Blood.Compiler.Own.Vacancies.Witness

namespace Blood.Compiler.Own.Numbers
open Vacancies (Instruction Answer Slot Snapshot OpId LoanId)
open Vacancies.Snapshot (Reported)
open Dataflow (Monitor Before Graph Arrives)

variable {t : Snapshot} {c : Dataflow.Certificate Instruction (List Vacancies.Row)}
  {v : Vacancies.Site} {op : OpId} {a : Answer} {trace : List Instruction} {g : Graph Instruction}

/-- Forget a remembered take on *any* indexed store. No assumption that
different slot keys must designate different runtime elements is needed. -/
def since (s : Slot) : Monitor Instruction Bool where
  start := false
  step x i := match i with
    | .remove u _ _ => x || u.slot == s
    | .store .. => false

/-- An instruction that cannot assign an indexed element. -/
def notStore : Instruction → Prop
  | .remove .. => True
  | .store .. => False

/-- There was a take at this slot after the most recent indexed store. -/
def Open (s : Slot) (history : List Instruction) : Prop :=
  ∃ pre u l k post, history = pre ++ .remove u l k :: post ∧ u.slot = s ∧
    ∀ i ∈ post, notStore i

theorem open_append {s : Slot} {u : Vacancies.Site} {l : LoanId} {k : OpId}
    (prior : Open s trace) : Open s (trace ++ [.remove u l k]) := by
  obtain ⟨pre, site, loan, id, post, rfl, hs, rest⟩ := prior
  refine ⟨pre, site, loan, id, post ++ [.remove u l k], by simp, hs, ?_⟩
  intro i hi
  rcases List.mem_append.mp hi with h | h
  · exact rest i h
  · obtain rfl := List.mem_singleton.mp h
    trivial

theorem since_sound {s : Slot}
    (yes : trace.foldl (since s).step (since s).start = true) : Open s trace := by
  suffices ∀ prior flag, (flag = true → Open s prior) →
      trace.foldl (since s).step flag = true → Open s (prior ++ trace) by
    exact this [] false (by simp) yes
  clear yes
  induction trace with
  | nil => intro prior flag inv h; simpa using inv h
  | cons i rest ih =>
    intro prior flag inv h
    rw [List.foldl_cons] at h
    rw [← List.singleton_append, ← List.append_assoc]
    apply ih _ _ _ h
    cases i with
    | store => simp [since]
    | remove u l k =>
      simp only [since, Bool.or_eq_true, beq_iff_eq]
      rintro (old | same)
      · exact open_append (inv old)
      · exact ⟨prior, u, l, k, [], rfl, same, by simp⟩

/-- Search for a counterexample to the stronger condition before any
accepted store, including the first visit of a loop. -/
def uninterrupted (g : Graph Instruction) : Bool :=
  g.blocks.all fun b => b.code.all fun i => match i with
    | .remove .. => true
    | .store u _ answer =>
        answer.action != .intoEmpty ||
        !(since u.slot).possible g (2 * g.blocks.length) (fun openSlot atOp =>
            atOp == i && !openSlot)

theorem uninterrupted_sound (ok : t.Checked c) (verified : uninterrupted c.graph = true)
    (visit : Before c.graph trace (.store v op a)) (filled : a.action = .intoEmpty) :
    Open v.slot trace := by
  obtain ⟨b, hb, hi⟩ := Vacancies.Snapshot.reported visit
  have test := List.all_eq_true.mp (List.all_eq_true.mp verified b hb) _ hi
  simp only [filled, bne_self_eq_false, Bool.false_or, Bool.not_eq_true'] at test
  apply since_sound
  cases h : trace.foldl (since v.slot).step (since v.slot).start with
  | true => rfl
  | false =>
    exact False.elim (Bool.false_ne_true (test.symm.trans
      (ok.monitor_iff.mpr ⟨trace, _, visit, by simp [h]⟩)))

theorem past_blocks {j : Nat} {i : Instruction} (path : Arrives g j trace) (h : i ∈ trace) :
    Reported g i := by
  induction path with
  | start => contradiction
  | edge _ read _ ih =>
    rcases List.mem_append.mp h with prev | last
    · exact ih prev
    · exact ⟨_, List.mem_of_getElem? read, last⟩

theorem past {i current : Instruction} (visit : Before g trace current) (h : i ∈ trace) :
    Reported g i := by
  obtain ⟨_, _, _, _, _, path, read, split, rfl⟩ := visit.visit
  rcases List.mem_append.mp h with prev | last
  · exact past_blocks path prev
  · exact ⟨_, List.mem_of_getElem? read, by simp [split, last]⟩

theorem resolved {i : Instruction} (ok : t.Checked c) (h : Reported c.graph i) : t.resolves i := by
  obtain ⟨b, hb, hi⟩ := h
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hb
  exact ok.graph.2.2 r hr i hi

/-- For arbitrary concrete index computations and inputs, every reported refill
that passes both checks has an earlier take at that logical location and no
intervening indexed store. The check uses no separation premise for nonmatches. -/
theorem uninterrupted_refill {input : Input} {cert : Certificate} (ok : t.Checked c)
    (values : cert.accepts ⟨input, t.paths.bindings⟩ t.names = true)
    (verified : uninterrupted c.graph = true) (visit : Before c.graph trace (.store v op a))
    (filled : a.action = .intoEmpty) :
    ∃ pre u loan id post, trace = pre ++ .remove u loan id :: post ∧
      (∀ i ∈ post, notStore i) ∧ ∀ {args p q l r},
        Access ⟨input, t.paths.bindings⟩ args u.place p l →
        Access ⟨input, t.paths.bindings⟩ args v.place q r →
        p.root = q.root ∧ p.steps.map (Step.denote l) = q.steps.map (Step.denote r) := by
  obtain ⟨pre, u, loan, id, post, eq, same, clear⟩ := uninterrupted_sound ok verified visit filled
  have taken : Instruction.remove u loan id ∈ trace := by simp [eq]
  have left : Vacancies.Program.lookup t.paths.bindings t.paths.mapping t.names u.place =
      some u.slot := resolved ok (past visit taken)
  rw [same] at left
  exact ⟨pre, u, loan, id, post, eq, clear, fun useL useR =>
    same_location ok.paths values left (ok.address visit) useL useR⟩

end Blood.Compiler.Own.Numbers
