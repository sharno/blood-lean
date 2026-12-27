import Blood.Compiler.Infer.Intern.Source.Links

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Outcome Exit unbind repeatWhile resume thenDo forRange)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

variable {lib : Library} {i n count cap : Nat} {ns : List Ty} {bs : Buckets} {f g : Frame}
  {ix out : Storage} {pass : Pass}

theorem place_length (ran : f.placeAt ⟨i⟩ = some bs) : bs.length = f.buckets.length := by
  simp only [Frame.placeAt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ran
  obtain ⟨_, _, _, _, a, _, rfl⟩ := ran
  cases a <;> simp [place]

/-- Rebuilding a bucket vector cannot alter the node or hash inputs. -/
theorem rebuild_columns (ran : fill .rebuild i n f = some g) :
    g.nodes = f.nodes ∧ g.hashes = f.hashes ∧ g.buckets.length = f.buckets.length := by
  induction n generalizing i f with
  | zero => cases ran; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    simp only [fill, Pass.prepare, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at ran
    obtain ⟨_, inserted, rest⟩ := ran
    obtain ⟨ns, hs, len⟩ := ih rest
    exact ⟨ns, hs, len.trans (place_length inserted)⟩

/-- The range sees the updated physical frame after every insertion.
Rehashing replaces a local vector. Backfilling updates two fields of
the mutable receiver. Both use the same physical placement proof. -/
theorem range {σ α : Type} (env : Frame → σ) (step : Nat → σ → Outcome σ α)
    (each : ∀ {f current : Frame} {i : Nat} {bs : Buckets},
      i < 2^32 → Capacity f.buckets.length → pass.prepare f i = some current →
      current.placeAt ⟨i⟩ = some bs →
      step i (env f) = some (.normal, env { current with buckets := bs }))
    (fits : i+n ≤ 2^32) (capacity : Capacity f.buckets.length) (ran : fill pass i n f = some g) :
    forRange step i n (env f) = some (.normal, env g) := by
  induction n generalizing i f with
  | zero => cases ran; rfl
  | succ n ih =>
    simp only [fill, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨current, prepared, bs, inserted, rest⟩ := ran
    have same : current.buckets = f.buckets := by
      cases pass with
      | rebuild => cases prepared; rfl
      | backfill hash =>
        simp only [Pass.prepare, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at prepared
        obtain ⟨_, _, rfl⟩ := prepared
        rfl
    have cap : Capacity bs.length := by rw [place_length inserted, same]; exact capacity
    rw [forRange, each (by omega) capacity prepared inserted]
    exact ih (by omega) cap rest

end Blood.Compiler.Infer.Intern.Source
