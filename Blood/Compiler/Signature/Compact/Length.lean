import Blood.Compiler.Signature.Compact.Scan

namespace Blood.Compiler.Signature.Compact

/-- The two outputs together cannot exceed the number of visited paths.
An exact duplicate contributes to neither. -/
theorem step_length (s : State) (m : Mode) (p : ParamPath) :
    (s.step m p).kept.length + (s.step m p).moved.length ≤
      s.kept.length + s.moved.length + 1 := by
  unfold State.step State.place
  cases representative m p (prune p s.stack) with
  | none => simp; omega
  | some q => by_cases same : p = q <;> simp [same, Nat.add_assoc]

theorem scan_length (s : State) (m : Mode) (ps : List ParamPath) :
    (scan m ps s).kept.length + (scan m ps s).moved.length ≤
      s.kept.length + s.moved.length + ps.length := by
  induction ps generalizing s with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    change (scan m ps (s.step m p)).kept.length + (scan m ps (s.step m p)).moved.length ≤ _
    exact Nat.le_trans (ih _) (by have := step_length s m p; rw [List.length_cons]; omega)

theorem normalize_length (m : Mode) (ps : List ParamPath) :
    (normalize m ps).kept.length + (normalize m ps).moved.length ≤ ps.length := by
  have bound := scan_length initial m (sort ps)
  rw [(sorted ps).perm.length_eq] at bound
  simpa [normalize, initial] using bound

end Blood.Compiler.Signature.Compact
