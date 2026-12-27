import Blood.Compiler.Infer.Intern.Total

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- A successful walk has physically read the reported terminal cell. -/
def Terminal (f : Frame) (q : Key) : Answer → Prop
  | .gap slot => f.buckets[slot]? = some none
  | .found slot id => f.buckets[slot]? = some (some id) ∧
      f.hashes[id.index]? = some q.hash ∧ f.nodes[id.index]? = some q.node

theorem read_stop (done : f.read q i = some (.stop answer)) :
    i = answer.slot ∧ Terminal f q answer := by
  cases atSlot : f.buckets[i]? with
  | none => simp [Frame.read, atSlot] at done
  | some item =>
    cases item with
    | none =>
      rw [gap_read atSlot] at done
      cases done
      exact ⟨rfl, atSlot⟩
    | some id =>
      cases cached : f.hashes[id.index]? with
      | none => simp [Frame.read, atSlot, cached] at done
      | some h =>
        cases node : f.nodes[id.index]? with
        | none => by_cases eq : h = q.hash <;> simp [Frame.read, atSlot, cached, node, eq] at done
        | some row =>
          rw [row_read atSlot cached node] at done
          split at done
          · rename_i eq
            cases done
            exact ⟨rfl, atSlot, cached.trans (congrArg some eq.1), node.trans (congrArg some eq.2)⟩
          · cases done

theorem terminal (ran : f.walk q n i = some answer) : Terminal f q answer := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    cases h : f.read q i with
    | none => simp [Frame.walk, h] at ran
    | some d =>
      cases d with
      | stop a =>
        rw [stop h] at ran
        cases ran
        exact (read_stop h).2
      | next => exact ih ((next h n).symm.trans ran)

/-- To replay a probe it is enough to preserve the collisions it
passed and supply the intended answer at its old stopping point. -/
theorem replay {result : Answer} (eq : g.buckets.length = f.buckets.length)
    (step : ∀ i, f.read q i = some .next → g.read q i = some .next)
    (last : ∀ i, f.read q i = some (.stop answer) → g.read q i = some (.stop result))
    (ran : f.walk q n i = some answer) : g.walk q n i = some result := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    cases h : f.read q i with
    | none => simp [Frame.walk, h] at ran
    | some d =>
      cases d with
      | stop a =>
        rw [stop h] at ran
        cases ran
        exact stop (last i h) n
      | next =>
        rw [next (step i h), eq]
        exact ih ((next h n).symm.trans ran)

/-- Inserting at an empty cell can only affect probes that would
have ended in that particular vacancy. -/
structure Keeps (f g : Frame) : Prop where
  /-- The same bit mask is used throughout both walks. -/
  capacity : g.buckets.length = f.buckets.length
  /-- The same candidates remain at all previously occupied positions. -/
  old : ∀ {i : Nat} {id : TypeId}, f.buckets[i]? = some (some id) →
    g.buckets[i]? = some (some id) ∧ g.hashes[id.index]? = f.hashes[id.index]? ∧
      g.nodes[id.index]? = f.nodes[id.index]?

theorem Keeps.read (same : Keeps f g) (hit : f.buckets[i]? = some (some id)) (q : Key) :
    g.read q i = f.read q i := by
  obtain ⟨new, cached, row⟩ := same.old hit
  simp [Frame.read, hit, new, cached, row]

theorem Keeps.next (same : Keeps f g) (i : Nat) (step : f.read q i = some .next) :
    g.read q i = some .next := by
  cases atSlot : f.buckets[i]? with
  | none => simp [Frame.read, atSlot] at step
  | some item =>
    cases item with
    | none => rw [gap_read atSlot] at step; cases step
    | some id => exact (same.read atSlot q).trans step

theorem Keeps.probe {result : Answer} (same : Keeps f g)
    (last : ∀ i, f.read q i = some (.stop answer) → g.read q i = some (.stop result))
    (ran : f.probe q = some answer) : g.probe q = some result := by
  rw [Frame.probe, same.capacity]
  exact replay same.capacity same.next last ran

theorem Keeps.found (same : Keeps f g) (ran : f.probe q = some (.found i id)) :
    g.probe q = some (.found i id) := by
  apply same.probe _ ran
  intro j done
  obtain ⟨rfl, hit, _⟩ := read_stop done
  exact (same.read hit q).trans done

theorem Keeps.fill (same : Keeps f g) (ran : f.probe q = some (.gap i))
    (filled : g.buckets[i]? = some (some id)) (cached : g.hashes[id.index]? = some q.hash)
    (row : g.nodes[id.index]? = some q.node) : g.probe q = some (.found i id) := by
  apply same.probe _ ran
  intro j done
  obtain ⟨rfl, _⟩ := read_stop done
  simpa using row_read filled cached row q

end Blood.Compiler.Infer.Intern
