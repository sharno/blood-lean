import Blood.Soundness

namespace Blood

/-- A tree of values. No pointers or aliasing between sibling fields. -/
inductive Value where
  /-- An opaque leaf. Its payload has no effect on control flow. -/
  | scalar (data : Nat)
  /-- An absent field has no subtree to read or update. -/
  | record (fields : Field → Option Value)

/-- Read the whole subtree, returning `none` if any projection fails. -/
def Value.read : Value → Path → Option Value
  | value, [] => some value
  | .scalar _, _ :: _ => none
  | .record fields, field :: rest => (fields field).bind (·.read rest)

/-- Replace any existing subtree. The new value is unconstrained, so the
proof must cover arbitrary assignments, even ones that change record shape. -/
inductive Write : Value → Path → Value → Prop where
  /-- The target has been reached. -/
  | replace {before after} : Write before [] after
  /-- Change one child and preserve its siblings. -/
  | field {fields : Field → Option Value} {key child rest updated} :
      fields key = some child → Write child rest updated →
      Write (.record fields) (key :: rest)
        (.record fun f => if f = key then some updated else fields f)

/-- Apply the writes in execution order. -/
inductive ApplyWrites : Value → List Path → Value → Prop where
  /-- An empty trace preserves the entire value. -/
  | done {v} : ApplyWrites v [] v
  /-- Each write acts on the result of the preceding writes. -/
  | cons {before target middle rest after} :
      Write before target middle → ApplyWrites middle rest after →
      ApplyWrites before (target :: rest) after

variable {before after : Value} {target view : Path}

/-- Paths that diverge at any field refer to disjoint subtrees. -/
theorem Write.preserves (edit : Write before target after) (apart : ¬ Overlap view target) :
    after.read view = before.read view := by
  induction edit generalizing view with
  | replace => simp [Overlap] at apart
  | @field fields key child rest updated found _ ih =>
    cases view with
    | nil => simp [Overlap] at apart
    | cons head tail =>
      by_cases same : head = key
      · subst head
        simp [Overlap] at apart
        simp [Value.read, found, ih (by simpa [Overlap] using apart)]
      · simp [Value.read, same]

variable {n : Nat} {p : Program n} {s : Summary n} {entry : Cmd n} {trace : List Path}

/-- A bound on a trace is enough to protect a disjoint view, regardless of
which checker supplied the bound. -/
theorem Covers.preserves {claims : List Path} (bound : Covers claims trace)
    (ok : avoids view claims = true) (effects : ApplyWrites before trace after) :
    after.read view = before.read view := by
  induction effects with
  | done => rfl
  | cons edit _ ih =>
    rw [ih (fun path mem => bound path (List.mem_cons_of_mem _ mem))]
    exact edit.preserves (bound.apart ok _ List.mem_cons_self)

/-- A live view observes the same subtree after every finite execution prefix.
In particular, a successful read cannot turn into a missing field. -/
theorem view_preserved (ok : accepts p s entry view = true)
    (run : Trace p [([], entry)] trace) (effects : ApplyWrites before trace after) :
    after.read view = before.read view := by
  simp only [accepts, Bool.and_eq_true] at ok
  exact (summary_sound ok.1 run).preserves ok.2 effects

end Blood
