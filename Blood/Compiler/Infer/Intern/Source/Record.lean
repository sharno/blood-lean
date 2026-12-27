import Blood.Compiler.Infer.Intern.Source.SyncCode
import Blood.Compiler.Infer.Intern.Source.Grow

namespace Blood.Compiler.Infer.Intern.Source.Record
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}
variable {h : UInt64} {slot idx : Nat}

/-- The new node has already been pushed, while the hash is an input. -/
abbrev args : Scope :=
  [("nodes", .nodes), ("ix", .ix), ("h", .hash), ("slot", .size), ("idx", .size)]

/-- Count immediately after the last append. -/
def total : Term args .size := .two .plus (read "idx") (.lit (.num 1))

/-- The old slot is valid only on the path that does not rebuild. -/
def publish : Code none args :=
  .branch (overloaded total (bucketCount (read "ix")))
    (.act (.grow (read "nodes") (ref "ix" .ix) total))
    (.act (.set (.field (ref "ix" .ix)) (read "slot")
      (.one .occupied (.one .narrow (read "idx")))))

/-- Install the hash before a possible rebuild can inspect it. -/
def code : Routine actions args none where
  visibility := .priv
  name := "ty_ix_record_hashed"
  passing := fun n => if n = "ix" then .mutable else .value
  body :=
    .seq (.act (.pushHash (ref "ix" .ix) (read "h"))) <|
      .seq (.act (.indexed (ref "ix" .ix) total)) publish

/-- The intermediate receiver after both unconditional writes. -/
def added (ix : Storage) (h : UInt64) (idx : Nat) : Storage :=
  ⟨ix.hashes ++ [h], ix.buckets, idx + 1⟩

theorem next (lib : Library) (ns : List Ty) (ix : Storage) (h : UInt64) (slot : Nat)
    (fits : idx < 2^32) :
    total.eval (meaning lib) (ns, ix, h, slot, idx, ()) = some (idx+1) := by
  change word (idx+1) = _
  exact ite_eq_left (by omega)

theorem published (valid : Grows lib) (fuel : Nat) (fits : idx < 2^32)
    (length : ix.hashes.length = idx) (bound : ix.buckets.length ≤ 2^33)
    (inside : slot < ix.buckets.length) (ran : record ns ix h slot idx = some out) :
    publish.run (runtime lib) fuel (ns, added ix h idx, h, slot, idx, ()) =
      some (.normal, ns, out, h, slot, idx, ()) := by
  have test := load (capacity := bucketCount (read "ix"))
    (next lib ns (added ix h idx) h slot fits) rfl (show idx+1 ≤ 2^32 from fits) bound
  rw [publish, Stmt.run, test]
  simp only [record] at ran
  split at ran
  · rename_i full
    have count : (added ix h idx).hashes.length ≤ 2^32 := by simp [added, length]; omega
    have rebuilt := valid fits count ran
    simp only [full, decide_true, Option.bind_eq_bind, Option.bind_some, runtime, meaning, id_eq, ↓reduceIte,
      Stmt.run, act]
    erw [next lib ns (added ix h idx) h slot fits]
    simp [Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Ref.get, Ref.set, args, rebuilt]
  · rename_i room
    cases ran
    have nar : narrow idx = some ⟨idx⟩ := ite_eq_left fits
    simp [decide_eq_false room, runtime, meaning, Stmt.run, act, Prove.Source.Typed.Term.eval,
      read, ref, Prove.Source.resolve, Ref.get, Ref.set, args, Target.get,
      Target.set, put, added, inside, nar]

theorem exec (valid : Grows lib) (fuel : Nat) (fits : idx < 2^32)
    (length : ix.hashes.length = idx) (bound : ix.buckets.length ≤ 2^33)
    (inside : slot < ix.buckets.length) (ran : record ns ix h slot idx = some out) :
    code.exec (runtime lib) fuel (ns, ix, h, slot, idx, ()) =
      some (ns, out, h, slot, idx, ()) := by
  have changed := published valid fuel fits length bound inside ran
  have inc := next lib ns { ix with hashes := ix.hashes ++ [h] } h slot fits
  simp [code, Routine.exec, Stmt.run, act, runtime, meaning, Prove.Source.Typed.Term.eval, read,
    ref, Prove.Source.resolve, Ref.get, Ref.set, args, thenDo]
  erw [inc]
  simp only [Option.bind_some]
  erw [changed]
  rfl

/-- Preconditions obtained from a synchronized receiver and a probe miss. -/
def Linked (lib : Library) : Prop :=
  ∀ {ns : List Ty} {ix out : Storage} {h : UInt64} {slot idx : Nat},
    idx < 2^32 → ix.hashes.length = idx → ix.buckets.length ≤ 2^33 →
    slot < ix.buckets.length → record ns ix h slot idx = some out → lib.record ns ix h slot idx = some out

end Blood.Compiler.Infer.Intern.Source.Record
