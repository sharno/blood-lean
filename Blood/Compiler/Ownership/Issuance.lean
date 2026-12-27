import Blood.Compiler.Ownership.Revocation
import Blood.Compiler.Ownership.Primitives

namespace Blood.Compiler.Ownership

variable {α : Type} {b : Body} {s t u : Store α} {p q : Place}
  {v w old : Cell α} {f : Place → Bool} {l : Lender} {ids : List Nat}
variable {dst src : Nat} {site : Site} {kind : Intrinsic} {args : List Arg} {op : Op}

/-- A fresh direct loan can only arise by reading an owner, explicitly
lending an anchor or slicing owned text. Copying and slicing a handle
preserve the original loan instead. -/
inductive Issued (s : Store α) : Op → Place → Prop where
  /-- Observe this owner by reference, without consuming it. -/
  | read {dst : Nat} {site : Site} {token : α} (byRef : site.release = .read)
      (owner : Store.fetch site.place s = some (.owner token)) :
      Issued s (.read dst site) site.place
  /-- The checked lend primitive selected this place. -/
  | lend {dst : Nat} {site : Site} {v : Cell α} (hit : s.lookup site.place = some v)
      (anchor : Anchor v) : Issued s (.intrinsic dst .lend [.site site]) site.place
  /-- The base of a new slice is an owner held in a temporary. -/
  | slice {dst src lo hi : Nat} {token : α} (owner : Store.fetch (temp src) s = some (.owner token)) :
      Issued s (.intrinsic dst .slice [.temp src, .temp lo, .temp hi]) (temp src)

theorem Issued.anchor (new : Issued s op p) : ∃ v, s.lookup p = some v ∧ Anchor v := by
  cases new with
  | read _ owner | slice owner => exact ⟨_, (Option.filter_eq_some_iff.mp owner).1, .owner _⟩
  | lend hit anchor => exact ⟨_, hit, anchor⟩

/-- Physical exclusions for ordinary operations include temporary
destinations, moved sources and every projection of an ending local. -/
def Spares (p : Place) : Op → Prop
  | .read dst site => p ≠ temp dst ∧ (site.release = .take → p ≠ site.place)
  | .fill dst src => p ≠ temp src ∧ p ≠ dst
  | .scopeEnd locals => ending locals p = false
  | .make dst .. | .pure dst .. | .intrinsic dst .. => p ≠ temp dst
  | .call .. | .bind .. | .closure .. | .invoke .. | .enter _ | .leave _ => False

/-- The very same anchor persists throughout this transition. -/
def Keeps (s t : Store α) (p : Place) : Prop :=
  ∀ {v}, Anchor v → s.lookup p = some v → t.lookup p = some v

theorem Written.spares (write : Written s t q w) (diff : p ≠ q) : Keeps s t p :=
  fun anchor hit => write.keeps _ (beq_eq_false_iff_ne.mpr diff) anchor hit

theorem Keeps.trans (first : Keeps s t p) (second : Keeps t u p) : Keeps s u p :=
  fun anchor found => second anchor (first anchor found)

theorem Borrowed.move {r : Place} (live : Borrowed t p) (safe : Safe b s)
    (ran : Store.move q r s = some t) :
    p ≠ q ∧ p ≠ r ∧ Keeps s t p ∧ Borrowed s p := by
  obtain ⟨left, right, old⟩ := live.moved safe ran
  obtain ⟨⟨_, _⟩, took, put⟩ := Option.bind_eq_some_iff.mp ran
  exact ⟨left, right, Keeps.trans ((take_lookup took).2.2.spares left) ((put_lookup put).spares right), old⟩

theorem Borrowed.put (live : Borrowed t p) (ran : Store.put q v s = some t) :
    p ≠ q ∧ Keeps s t p ∧ (Borrowed s p ∨ .storage p ∈ loans v) := by
  obtain ⟨other, old⟩ := live.written (put_lookup ran)
  exact ⟨other, (put_lookup ran).spares other, old⟩

theorem Borrowed.bits (live : Borrowed t p) (ran : Store.put q .bits s = some t) :
    p ≠ q ∧ Keeps s t p ∧ Borrowed s p := by
  obtain ⟨other, kept, old | empty⟩ := live.put ran
  · exact ⟨other, kept, old⟩
  · contradiction

/-- Trace one read backwards, including a move through a temporary. -/
theorem Borrowed.read (live : Borrowed t p) (safe : Safe b s)
    (ran : Store.read site (temp dst) s = some t) :
    Spares p (.read dst site) ∧ Keeps s t p ∧ (Borrowed s p ∨ Issued s (.read dst site) p) := by
  rw [Store.read] at ran
  split at ran
  · obtain ⟨left, right, kept, old⟩ := live.move safe ran
    exact ⟨⟨right, fun _ => left⟩, kept, .inl old⟩
  · contradiction
  all_goals
    rename_i how
    obtain ⟨cell, hit, put⟩ := Option.bind_eq_some_iff.mp ran
    have different : site.release = .take → p ≠ site.place := by simp [how]
    cases cell with
    | hole => contradiction
    | bits | loan | «package» =>
      obtain ⟨away, kept, old⟩ := live.put put
      exact ⟨⟨away, different⟩, kept, .inl (old.elim id (Borrowed.fetch hit))⟩
    | owner id =>
      simp only at put
      split at put <;> try contradiction
      rename_i byRef
      obtain ⟨away, kept, old | fresh⟩ := live.put put
      · exact ⟨⟨away, different⟩, kept, .inl old⟩
      · obtain rfl := Lender.storage.inj (List.mem_singleton.mp fresh)
        exact ⟨⟨away, different⟩, kept, .inr (.read (beq_iff_eq.mp byRef) hit)⟩

theorem primitive_source (allowed : anchors s kind args = true)
    (ran : Store.primitive s kind args = some v) (fresh : .storage p ∈ loans v) :
    Borrowed s p ∨ Issued s (.intrinsic dst kind args) p := by
  unfold Store.primitive at ran
  split at ran
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ran
    obtain rfl := Lender.storage.inj (List.mem_singleton.mp fresh)
    simp only [anchors, Option.any_eq_true, decide_eq_true_eq] at allowed
    obtain ⟨_, hit, anchor⟩ := allowed
    exact .inr (.lend hit anchor)
  · split at ran <;> cases ran <;> contradiction
  · split at ran
    · split at ran
      · rename_i token hit
        cases ran
        obtain rfl := Lender.storage.inj (List.mem_singleton.mp fresh)
        exact .inr (.slice hit)
      · rename_i source hit
        cases ran
        exact .inl (.fetch hit fresh)
      all_goals contradiction
    · contradiction
  all_goals contradiction

/-- A surviving direct loan either already existed or was issued
here. Neither alternative permits writing its lender in this step. -/
theorem Borrowed.execute (live : Borrowed t p) (safe : Safe b s)
    (allowed : admissible s op = true) (ran : Compiler.execute op s = some t) :
    Spares p op ∧ Keeps s t p ∧ (Borrowed s p ∨ Issued s op p) := by
  unfold Compiler.execute at ran
  split at ran
  case isFalse => contradiction
  cases op with
  | read => exact live.read safe ran
  | fill =>
    obtain ⟨src, dst, kept, old⟩ := live.move safe ran
    exact ⟨⟨src, dst⟩, kept, .inl old⟩
  | scopeEnd =>
    obtain ⟨alive, old⟩ := live.ending ran
    exact ⟨alive, scope_keeps ran p alive, .inl old⟩
  | make dst shape parts =>
    obtain ⟨_, gatheredAll, put⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨diff, kept, old | fresh⟩ := live.put put
    · exact ⟨diff, kept, .inl old⟩
    · obtain ⟨_, _, prev⟩ := gathered gatheredAll _ fresh
      exact ⟨diff, kept, .inl (.fetch prev (List.mem_singleton_self _))⟩
  | pure =>
    rw [Compiler.transfer] at ran
    split at ran <;> try contradiction
    obtain ⟨diff, kept, old⟩ := live.bits ran
    exact ⟨diff, kept, .inl old⟩
  | intrinsic =>
    obtain ⟨_, produced, put⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨diff, kept, old | fresh⟩ := live.put put
    · exact ⟨diff, kept, .inl old⟩
    · exact ⟨diff, kept, primitive_source allowed produced fresh⟩
  | call | bind | closure | invoke | enter | leave => contradiction

end Blood.Compiler.Ownership
