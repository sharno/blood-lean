import Blood.Compiler.Own.Flow.Formal

namespace Blood.Compiler.Own.Flow
open Overlap (Key)
open Raw (State)
open Intern (atId PathKey key base)

variable {s : State} {input : UInt32} {xs : List Key} {i : Id} {p : Raw.Path} {a : Address}

/-- Traversing a concatenation has the same failure point as two
separate lookups. In particular a successful query witnesses the
presence of each shorter prefix. -/
theorem locate_append (s : State) (arg : Nat) (xs ys : List Key) :
    locate s arg (xs ++ ys) = (locate s arg xs).bind fun j => follow s j ys := by
  simp [locate, follow, List.foldlM_append, Option.bind_assoc]

theorem stored_prefix (ok : Ready s) (hit : locate s input.toNat xs = some i)
    (pre : a.Covers ⟨.local input.toNat, xs⟩) :
    ∃ (j : Id) (q : Raw.Path), s.paths[j.index]? = some q ∧ q.addr = a := by
  obtain ⟨r, ys⟩ := a
  obtain ⟨hr, rest, suffixEq⟩ := pre
  change r = .local input.toNat at hr
  change ys ++ rest = xs at suffixEq
  subst r xs
  rw [locate_append] at hit
  obtain ⟨j, found, _⟩ := Option.bind_eq_some_iff.mp hit
  exact ⟨j, (stored_param (d := ⟨s, []⟩) ok).mp found⟩

/-- Attach arbitrary address-indexed classifications to a constructed
tree. No assumption about the compiler's type analysis is hidden here. -/
def label (s : State) (classify : Address → Handle) : Domains :=
  ⟨s, s.paths.map (fun path => classify path.addr)⟩

theorem handle_eq (classify : Address → Handle) (row : s.paths[i.index]? = some p) :
    (label s classify).handle i = classify p.addr := by
  simp [label, Domains.handle, row]

/-- Address-only criterion. The borrowed slot itself can contribute
a handle only if we are borrowing its value. -/
def Reaches (classify : Address → Handle) (a : Address) (access : Access) : Prop :=
  (access = .value ∧ Test.reference.accept (classify a) = true) ∨
  ∃ b : Address, b.Above a ∧ Test.reference.accept (classify b) = true

theorem self_eq (classify : Address → Handle) (row : s.paths[i.index]? = some p) (a : Access) :
    selfHeld (label s classify) i a = true ↔
      a = .value ∧ Test.reference.accept (classify p.addr) = true := by
  cases a <;> simp [selfHeld, handle_eq classify row]

/-- No physical ids or parent pointers appear on the right. -/
theorem forwards_eq (ok : Ready s) (hit : locate s input.toNat xs = some i)
    (classify : Address → Handle) (access : Access) :
    Forwards (label s classify) input xs access ↔
      Reaches classify ⟨.local input.toNat, xs⟩ access := by
  constructor
  · rintro ⟨j, p, row, addr, self | ⟨k, q, read, strict, yes⟩⟩
    · exact .inl (addr ▸ (self_eq (s := s) classify (i := j) row access).mp self)
    · rw [addr] at strict
      rw [handle_eq (s := s) classify (i := k) read] at yes
      exact .inr ⟨q.addr, strict, yes⟩
  · intro reaches
    obtain ⟨p, row, addr⟩ := (stored_param (d := label s classify) ok).mp hit
    refine ⟨i, p, row, addr, ?_⟩
    rcases reaches with self | ⟨b, above, yes⟩
    · left
      rw [self_eq (s := s) classify (i := i) row, addr]
      exact self
    · obtain ⟨j, q, read, eq⟩ := stored_prefix ok hit above.1
      exact .inr ⟨j, q, read, by rwa [eq, addr], by rwa [handle_eq classify read, eq]⟩

end Blood.Compiler.Own.Flow
