import Blood.Compiler.Infer.Intern.Correct

namespace Blood.Compiler.Infer.Intern.Tests

/-- Every key starts at the last bucket. -/
def constantHash : Hash := fun _ => 3

private def four : Frame :=
  table constantHash [.unit, .bool, .unit] [some ⟨1⟩, none, none, some ⟨0⟩]

theorem wrap_found : four.probe (key constantHash .bool) = some (.found 0 ⟨1⟩) := by
  decide +kernel

theorem wrap_gap : four.probe (key constantHash (.infer 0)) = some (.gap 1) := by
  decide +kernel

theorem first_duplicate : four.placeAt ⟨2⟩ = some four.buckets := by decide +kernel

theorem exhausted :
    four.walk (key constantHash (.infer 0)) 2 3 = none := by decide +kernel

theorem no_hash : ({ four with hashes := [] } : Frame).probe (key constantHash .unit) = none := by
  decide +kernel

theorem no_node : ({ four with nodes := [] } : Frame).probe (key constantHash .unit) = none := by
  decide +kernel

theorem reset (hash : Hash) :
    sync hash [.unit] ⟨four.hashes, four.buckets, 3⟩ = some (.scan, empty) := rfl

theorem threshold : choose 44 29 16 = some 64 ∧ choose 45 29 16 = some 128 := by decide +kernel

theorem largest : choose (2^32) 29 16 = some (2^33) := by decide +kernel

/-- One changed key has a different home bucket. A same-length
replacement that skips index invalidation can miss the new first ID. -/
theorem stale :
    let hash : Hash := fun t => if t = .bool then 1 else 0
    let old := storage hash [.unit] [some ⟨0⟩, none, none, none]
    let changed := [.bool]
    sync hash changed old = some (.hashed, old) ∧
      (Frame.mk changed old.hashes old.buckets).probe (key hash .bool) = some (.gap 1) ∧
      linear changed .bool = some ⟨0⟩ := by
  decide +kernel

end Blood.Compiler.Infer.Intern.Tests
