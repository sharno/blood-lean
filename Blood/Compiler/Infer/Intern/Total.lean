import Blood.Compiler.Infer.Intern.Round

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- No occupied bucket points outside either vector. -/
def Readable (f : Frame) : Prop :=
  ∀ {i : Nat} {id : TypeId}, f.buckets[i]? = some (some id) →
    id.index < f.nodes.length ∧ id.index < f.hashes.length

theorem gap_read (empty : f.buckets[i]? = some none) (q : Key) :
    f.read q i = some (.stop (.gap i)) := by simp [Frame.read, empty]

theorem row_read (hit : f.buckets[i]? = some (some id)) {h : UInt64}
    (cached : f.hashes[id.index]? = some h) (node : f.nodes[id.index]? = some row) (q : Key) :
    f.read q i =
      some (if h = q.hash ∧ row = q.node then .stop (.found i id) else .next) := by
  by_cases eq : h = q.hash <;> simp [Frame.read, hit, cached, node, eq]
  split <;> rfl

theorem Readable.one (safe : Readable f) (inside : i < f.buckets.length) (q : Key) :
    ∃ d, f.read q i = some d := by
  have hit := List.getElem?_eq_getElem inside
  cases eq : f.buckets[i] with
  | none => exact ⟨_, gap_read (hit.trans (congrArg some eq)) q⟩
  | some id =>
    have cand := hit.trans (congrArg some eq)
    obtain ⟨row, hash⟩ := safe cand
    exact ⟨_, row_read cand (List.getElem?_eq_getElem hash) (List.getElem?_eq_getElem row) q⟩

theorem stop (done : f.read q i = some (.stop answer)) (fuel : Nat) :
    f.walk q (fuel + 1) i = some answer := by simp [Frame.walk, done]

theorem next (step : f.read q i = some .next) (fuel : Nat) :
    f.walk q (fuel + 1) i = f.walk q fuel (mask f.buckets.length (i + 1)) := by
  simp [Frame.walk, step]

/-- If no match has ended the search earlier, the known empty
bucket ends it on or before the final iteration. -/
theorem reach (cap : Capacity f.buckets.length) (safe : Readable f)
    (inside : i < f.buckets.length) (empty : f.buckets[j]? = some none) (q : Key)
    {d : Nat} (within : d < n) (atGap : mask f.buckets.length (i + d) = j) :
    ∃ answer, f.walk q n i = some answer := by
  induction n generalizing i d with
  | zero => contradiction
  | succ n ih =>
    cases d with
    | zero =>
      rw [Nat.add_zero, cap.self inside] at atGap
      subst j
      exact ⟨_, stop (gap_read empty q) n⟩
    | succ d =>
      obtain ⟨decision, read⟩ := safe.one inside q
      cases decision with
      | stop answer => exact ⟨_, stop read n⟩
      | next =>
        rw [next read]
        exact ih (cap.lt _) (Nat.lt_of_succ_lt_succ within) ((cap.advance i d).trans atGap)

/-- A power-of-two table with a spare slot needs at most one visit
per bucket, including a wrap around the end of the vector. -/
theorem total (cap : Capacity f.buckets.length) (safe : Readable f)
    (space : used f.buckets < f.buckets.length) (q : Key) :
    ∃ answer, f.probe q = some answer := by
  obtain ⟨j, empty⟩ := hole space
  have inside := cap.lt q.hash.toNat
  obtain ⟨_, within, gap⟩ := cap.reaches inside (List.getElem?_eq_some_iff.mp empty).choose
  exact reach cap safe inside empty q within gap

end Blood.Compiler.Infer.Intern
