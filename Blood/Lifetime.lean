import Blood.Provenance

/-! A caller binds one returned view and may read it multiple times.
The caller's record has one distinct top-level field per local binding. -/
namespace Blood

/-- Actions after the return. Caller locals have unique names, even under shadowing. -/
inductive Event (m : Nat) where
  /-- Read the returned view. -/
  | use
  /-- Run a command from the write model. -/
  | run (cmd : Cmd m)
  /-- End the scope of one binding, removing its entire subtree. -/
  | leave (binding : Field)

variable {m n k : Nat}

/-- Backward liveness. `none` means no future read, whereas `some []` means
a read with no preceding writes. Scope exit conflicts like a whole-local write. -/
def liveWrites (s : Summary m) : List (Event m) → Option (List Path)
  | [] => none
  | .use :: rest => some ((liveWrites s rest).getD [])
  | .run cmd :: rest => (liveWrites s rest).map (writes s cmd ++ ·)
  | .leave key :: rest => (liveWrites s rest).map ([key] :: ·)

/-- Check the proposed origin and write summaries, then protect all possible
lenders until the result's last use. The caller provides no liveness annotations. -/
def checkReturn (p : Views n k) (s : Origins n k) (f : Fin n) (args : Fin k → Path)
    (w : Program m) (ws : Summary m) (events : List (Event m)) : Bool :=
  let targets := (liveWrites ws events).getD []
  validateOrigins p s && validate w ws &&
    (lenders (s f) args).all fun path => avoids path targets

/-- Out-of-scope bindings no longer have a value. -/
def Value.expire (key : Field) : Value → Value
  | .record fields => .record fun f => if f = key then none else fields f
  | .scalar n => .scalar n

/-- All callee frames have gone away. Dangling references yield `none`. -/
def observe (addr : Address) (store : Value) : Option Value :=
  match addr.root with
  | .frame _ => none
  | .caller => store.read addr.path

/-- Select any read in the schedule. Even a failed read is an observation.
A command may produce any finite trace, independently of the checker. -/
inductive Observes (w : Program m) (addr : Address) :
    Value → List (Event m) → Option Value → Prop where
  /-- Inspect this read. -/
  | here {store rest} :
      Observes w addr store (.use :: rest) (observe addr store)
  /-- Skip an earlier read without changing storage. -/
  | later {store rest result} :
      Observes w addr store rest result → Observes w addr store (.use :: rest) result
  /-- Apply the concrete writes before inspecting a subsequent read. -/
  | run {before after cmd trace rest result} :
      Trace w [([], cmd)] trace → ApplyWrites before trace after →
      Observes w addr after rest result → Observes w addr before (.run cmd :: rest) result
  /-- Discard the binding before inspecting a subsequent read. -/
  | leave {store key rest result} :
      Observes w addr (store.expire key) rest result →
      Observes w addr store (.leave key :: rest) result

private theorem expire_preserves {path : Path} {key : Field} {store : Value}
    (apart : ¬ Overlap path [key]) :
    (store.expire key).read path = store.read path := by
  cases path with
  | nil => simp [Overlap] at apart
  | cons head tail =>
    have ne : head ≠ key := by
      intro same
      subst head
      simp [Overlap] at apart
    cases store <;> simp [Value.expire, Value.read, ne]

variable {w : Program m} {ws : Summary m} {events : List (Event m)}
  {addr : Address} {result : Option Value} {store : Value}

-- The witness distinguishes an actual use with no preceding writes from a
-- dead result. This lets the induction discard events after the last use.
private theorem read_preserved (valid : validate w ws = true) (owner : addr.root = .caller)
    (seen : Observes w addr store events result) :
    ∃ targets, liveWrites ws events = some targets ∧
      (avoids addr.path targets = true → result = store.read addr.path) := by
  induction seen with
  | here => exact ⟨_, rfl, fun _ => by simp [observe, owner]⟩
  | later _ ih =>
    obtain ⟨targets, live, same⟩ := ih
    exact ⟨targets, by simp [liveWrites, live], same⟩
  | @run before after cmd trace rest result run effects _ ih =>
    obtain ⟨targets, live, same⟩ := ih
    refine ⟨writes ws cmd ++ targets, by simp [liveWrites, live], ?_⟩
    intro safe
    simp only [avoids, List.all_append, Bool.and_eq_true] at safe
    have allowed : accepts w ws cmd addr.path = true := by
      rw [accepts, valid, Bool.true_and]
      exact safe.1
    exact (same safe.2).trans (view_preserved allowed run effects)
  | @leave store key rest result _ ih =>
    obtain ⟨targets, live, same⟩ := ih
    refine ⟨[key] :: targets, by simp [liveWrites, live], ?_⟩
    intro safe
    simp only [avoids, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at safe
    exact (same safe.2).trans (expire_preserves safe.1)

/-- Every actual use of an accepted return reads exactly the value borrowed,
even when the caller has since left scopes or made further calls. -/
theorem lifetime_safe {p : Views n k} {s : Origins n k} {f : Fin n} {args : Fin k → Path}
    {mem : Owner → Value} {v : Value}
    (ok : checkReturn p s f args w ws events = true)
    (returned : Returns p mem 0 (incoming args) (p f) addr v)
    (seen : Observes w addr (mem .caller) events result) :
    result = some v := by
  simp only [checkReturn, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨owner, lender, read⟩ := no_frame_escape ok.1.1 returned
  obtain ⟨targets, live, same⟩ := read_preserved ok.1.2 owner seen
  have safe := ok.2 addr.path lender
  rw [live] at safe
  exact (same safe).trans read

end Blood
