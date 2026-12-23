import Blood.Compiler.Own.Vacancies.Sound
import Blood.Compiler.Dataflow.Product

namespace Blood.Compiler.Own.Vacancies.Snapshot
open Dataflow (Certificate Graph Before Arrives Monitor)

variable {t : Snapshot} {c : Certificate Instruction (List Row)}
  {v : Site} {op : OpId} {a : Answer} {trace : List Instruction}

/-- Concrete slot observation. It uses neither incoming rows nor compiler
answers, and has no uncertain state. -/
def monitor (s : Slot) : Monitor Instruction Bool where
  start := false
  step x i := update s x i.event

/-- Two observations per control-flow label. -/
def domain (g : Graph Instruction) : List (Nat × Bool) :=
  (List.range g.blocks.length).flatMap fun j => [(j, false), (j, true)]

theorem domain_length (g : Graph Instruction) : (domain g).length = 2 * g.blocks.length := by
  unfold domain
  generalize g.blocks.length = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Nat.mul_succ]
    rfl

/-- Search for the given pre-state at this exact store. -/
def possible (g : Graph Instruction) (v : Site) (op : OpId) (a : Answer) (vacant : Bool) :=
  (monitor v.slot).possible g (2 * g.blocks.length) fun before i =>
    i == .store v op a && before == vacant

/-- A checked graph gives a finite search bound for any Boolean observation. -/
theorem Checked.monitor_iff (ok : t.Checked c) {m : Monitor Instruction Bool}
    {test : Bool → Instruction → Bool} :
    m.possible c.graph (2 * c.graph.blocks.length) test = true ↔
      ∃ trace i, Before c.graph trace i ∧ test (trace.foldl m.step m.start) i = true := by
  have inBounds : ∀ j x path, Arrives c.graph j path →
      path.foldl m.step m.start = x → (j, x) ∈ domain c.graph := by
    intro j x path arr _
    obtain ⟨_, hj, _⟩ := ok.flow.arrives arr
    obtain ⟨b, hb⟩ := ok.flow.valid hj
    have range := (List.getElem?_eq_some_iff.mp hb).choose
    apply List.mem_flatMap.mpr
    exact ⟨j, List.mem_range.mpr range, by cases x <;> simp⟩
  rw [← domain_length]
  exact Monitor.possible_iff inBounds

theorem Checked.possible_iff (ok : t.Checked c) {vacant : Bool} :
    possible c.graph v op a vacant = true ↔
      ∃ prior, Before c.graph prior (.store v op a) ∧
        emptyAt (prior.map Instruction.event) v.slot = vacant := by
  rw [possible, ok.monitor_iff]
  simp [emptyAt, List.foldl_map, monitor]
  grind

/-- Membership concerns individual store operations, including their observed answers. -/
def Reported (g : Graph Instruction) (i : Instruction) : Prop :=
  ∃ b ∈ g.blocks, i ∈ b.code

theorem reported {g : Graph Instruction} {i : Instruction} (visit : Before g trace i) :
    Reported g i := by
  obtain ⟨_, b, _, _, _, _, read, split, _⟩ := visit.visit
  exact ⟨b, List.mem_of_getElem? read, by simp [split]⟩

/-- Require a realizing execution even for positive answers, so a claim
on unreachable code can never pass this stronger check vacuously. -/
def realized (g : Graph Instruction) : Bool :=
  g.blocks.all fun b => b.code.all fun i => match i with
    | .remove .. => true
    | .store v op a => possible g v op a a.refill

/-- Verify inclusion and independently prove a witness for every answer. -/
def audit (t : Snapshot) : Bool := t.check && t.decode.any (fun cert => realized cert.graph)

/-- Exact answers concern the syntactic control graph. Branch predicates
may rule out some of its paths for particular program inputs. -/
structure Exact (t : Snapshot) (c : Certificate Instruction (List Row)) : Prop
    extends Checked t c where
  /-- Each store has a finite execution exhibiting its stated observation. -/
  witnesses : realized c.graph = true

theorem audit_sound (h : t.audit = true) : ∃ cert, t.Exact cert := by
  obtain ⟨valid, rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨cert, ok⟩ := sound valid
  exact ⟨cert, ok, by simpa [ok.decoded] using rest⟩

theorem Exact.witness (ok : t.Exact c) (mem : Reported c.graph (.store v op a)) :
    ∃ prior, Before c.graph prior (.store v op a) ∧
      emptyAt (prior.map Instruction.event) v.slot = a.refill := by
  obtain ⟨b, hb, hi⟩ := mem
  have found := List.all_eq_true.mp (List.all_eq_true.mp ok.witnesses b hb) _ hi
  exact (ok.possible_iff).mp found

theorem Exact.record (ok : t.Exact c) (mem : Reported c.graph (.store v op a)) :
    a.action = .intoEmpty ↔ a.refill = true := by
  obtain ⟨_, path, _⟩ := ok.witness mem
  obtain ⟨xs, _, _, rfl⟩ := ok.store path
  simp [answer]

/-- Both directions for every indexed store. The reverse direction needs
an occupied path for each refusal, beyond the edge closure condition. -/
theorem Exact.iff_all_paths (ok : t.Exact c) (mem : Reported c.graph (.store v op a)) :
    a.action = .intoEmpty ↔ ∀ prior, Before c.graph prior (.store v op a) →
      emptyAt (prior.map Instruction.event) v.slot = true := by
  constructor
  · exact fun yes _ path => (ok.empty path yes).2
  · intro all
    obtain ⟨prior, path, eq⟩ := ok.witness mem
    exact (ok.record mem).mpr (eq.symm.trans (all prior path))

theorem Exact.occupied_path (ok : t.Exact c) (mem : Reported c.graph (.store v op a)) :
    a.action = .replaceOld ↔ ∃ prior, Before c.graph prior (.store v op a) ∧
      emptyAt (prior.map Instruction.event) v.slot = false := by
  have neg : a.action = .replaceOld ↔ a.action ≠ .intoEmpty := by cases a.action <;> simp
  rw [neg, ne_eq, ok.iff_all_paths mem]
  simp

end Blood.Compiler.Own.Vacancies.Snapshot
