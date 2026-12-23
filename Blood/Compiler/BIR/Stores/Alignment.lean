import Blood.Compiler.BIR.Stores.Result
import Blood.Compiler.Own.Numbers.Continuity

namespace Blood.Compiler.BIR.Stores
open Own.Vacancies (OpId Answer)
open Overlap (Bir)

/-- Three observations of one program, captured before and after BIR emission. -/
structure Sample where
  /-- Graph and solved flow rows. -/
  cfg : Own.Vacancies.Snapshot
  /-- Temporary definitions in CFG order. -/
  defs : Own.Numbers.Input
  /-- Store operations and the later verifier answer. -/
  bir : Snapshot
deriving DecidableEq

/-- The direct register numbering used by these writer outputs. -/
def toStep : Bir → Step Nat
  | .index i _ _ => .index i.toNat
  | .field i _ => .field i.toNat
  | .variant v i _ => .payload v.toNat i.toNat
  | .unionField i _ => .unionField i.toNat
  | .deref .. => .deref

/-- Recover a CFG address for a parameter or local stored in its own slot.
Equality against the exported binding will check both of these choices. -/
def Place.original (p : Place) : Compiler.Place :=
  ⟨.local p.root.toNat, p.steps.map toStep⟩

/-- The observed successful linear refill, with the two columns kept distinct. -/
abbrev accepted : Answer := ⟨true, .intoEmpty⟩

/-- What has to agree between the two invocations. The source register is
taken from the operation, the index registers from the binding, and the
action and refill bit from two independently emitted columns. -/
def aligned (x : Sample) (v : Own.Vacancies.Site) (op : OpId) (s : Store) : Bool :=
  x.bir.decisions == [⟨op.raw, .intoEmpty, true⟩] &&
  x.defs.ops[op.raw.toNat]?.any (fun row => match row with
    | .fill dst src _ => dst == v.place && src == s.src.toNat
    | .read .. | .bind .. | .literal .. | .cast .. | .unknown .. | .skip => false) &&
  (x.cfg.paths.bindings[v.place]?.map Own.Binding.place == some s.place.original) &&
  s.note == .plain && s.place.steps.any isIndex &&
  s.judge x.bir.slots x.bir.flags == some (.failed (s.fault .fillOccupied)) &&
  x.bir.observed == .failed (s.fault .fillOccupied)

/-- Bind a unique indexed BIR store to a reachable flow site. Require the
actual stored value and the complete address to survive lowering. -/
def Sample.check (x : Sample) : Bool :=
  x.cfg.decode.any fun c =>
    match x.bir.stores.filter (fun s => s.place.steps.any isIndex) with
    | [s] => c.graph.blocks.any fun b => b.code.any fun i => match i with
      | .store v op a => a == accepted && aligned x v op s
      | .remove .. => false
    | [] | _ :: _ :: _ => false

/-- The observations that can be concluded without trusting an association
by program name or position alone. -/
structure Correspond (x : Sample) (v : Own.Vacancies.Site) (op : OpId) (s : Store) : Prop where
  /-- Exactly this observed flow decision in the lowering probe. -/
  decision : x.bir.decisions = [⟨op.raw, .intoEmpty, true⟩]
  /-- Same fill operation and source register. -/
  value : ∃ freq, x.defs.ops[op.raw.toNat]? = some (.fill v.place s.src.toNat freq)
  /-- Same root, projections and index registers. -/
  address : x.cfg.paths.bindings[v.place]?.map Own.Binding.place = some s.place.original
  /-- Only one BIR write through an index. -/
  unique : x.bir.stores.filter (fun z => z.place.steps.any isIndex) = [s]
  /-- Writer annotation. -/
  plain : s.note = .plain
  /-- Isolated guard rejection, at the same coordinates. -/
  guardResult : s.judge x.bir.slots x.bir.flags = some (.failed (s.fault .fillOccupied))
  /-- Full ownership verifier output. -/
  observed : x.bir.observed = .failed (s.fault .fillOccupied)

theorem Sample.sound {x : Sample} (check : x.check = true) :
    ∃ c v op s, x.cfg.decode = some c ∧
      Own.Vacancies.Snapshot.Reported c.graph (.store v op accepted) ∧ Correspond x v op s := by
  simp only [Sample.check, Option.any_eq_true] at check
  obtain ⟨c, dec, ok⟩ := check
  split at ok
  · rename_i s one
    obtain ⟨b, mem, hit⟩ := List.any_eq_true.mp ok
    obtain ⟨i, hi, valid⟩ := List.any_eq_true.mp hit
    cases i with
    | remove => contradiction
    | store v op a =>
      simp only [aligned, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at valid
      obtain ⟨rfl, ⟨⟨⟨⟨⟨⟨decision, row, found, writes⟩, address⟩, note⟩, _⟩, result⟩, obs⟩⟩ := valid
      refine ⟨c, v, op, s, dec, ⟨b, mem, hi⟩,
        decision, ?_, address, one, note, result, obs⟩
      cases row <;> try contradiction
      simp only [Bool.and_eq_true, beq_iff_eq] at writes
      obtain ⟨rfl, rfl⟩ := writes
      exact ⟨_, found⟩
  all_goals contradiction

end Blood.Compiler.BIR.Stores
