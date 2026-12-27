import Blood.Compiler.Infer.Zonk.Single

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
variable {xs ys zs : List Nat} {ns : List Ty} {go : Go ι}
variable {flags : List Bool} {flag : Bool} {answer : Option TypeId} {answers : Answers}
  {provider : Provider ι}

/-- Only positions with a true flag need an original type ID. -/
def InRange (nodes : List Ty) (i : Nat) (flags : List Bool) : Prop :=
  ∀ j, flags[j]? = some true → i + j < nodes.length

theorem InRange.tail (valid : InRange ns i (flag :: flags)) : InRange ns (i+1) flags := by
  intro j hit
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact valid (j+1) hit

theorem InRange.of_length (small : flags.length ≤ ns.length) : InRange ns 0 flags := by
  intro j hit
  rw [Nat.zero_add]
  exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hit).choose small

/-- For an open position an absent result certifies an actual unresolved
path. For a skipped position it conveys no information. -/
inductive Item (c : Context ι) (ns : List Ty) (i : Nat) : Bool → Option TypeId → Prop where
  /-- The caller chose not to close this position. -/
  | skipped : Item c ns i false none
  /-- A solved input has a closed image. -/
  | done {y : TypeId} (image : Image c.nodes c.arena ns ⟨i⟩ y) : Item c ns i true (some y)
  /-- A genuinely blocked input has no answer. -/
  | blocked {v : Var} (first : Blocked c.nodes c.arena ⟨i⟩ v) : Item c ns i true none

theorem Item.grow {a b : Arena} {more : List Ty} (item : Item c ns i flag answer)
    (growth : Growth ns more a b) : Item c more i flag answer := by
  cases item with
  | skipped => exact .skipped
  | blocked first => exact .blocked first
  | done image => exact .done (image.grow growth)

/-- Each answer is interpreted in the final table, including early
answers returned before a later root triggered interning. -/
inductive Items (c : Context ι) (ns : List Ty) : Nat → List Bool → Answers → Prop where
  /-- No extra answers. -/
  | nil {i : Nat} : Items c ns i [] []
  /-- Position and order are preserved even across skipped roots. -/
  | cons {i : Nat} {flag : Bool} {answer : Option TypeId} {flags : List Bool} {answers : Answers}
      (head : Item c ns i flag answer) (tail : Items c ns (i+1) flags answers) :
      Items c ns i (flag :: flags) (answer :: answers)

theorem Items.length (result : Items c ns i flags answers) : answers.length = flags.length := by
  induction result with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem Items.lookup (result : Items c ns i flags answers)
    (j : Nat) (hit : flags[j]? = some flag) :
    ∃ item, answers[j]? = some item ∧ Item c ns (i+j) flag item := by
  induction result generalizing j with
  | nil => simp at hit
  | @cons i f a fs as head _ ih =>
    cases j with
    | zero =>
      cases Option.some.inj hit
      exact ⟨a, rfl, head⟩
    | succ j =>
      rw [show i + (j+1) = i + 1 + j by omega]
      exact ih j hit

theorem select_total (live : Live c [] s) (valid : InRange c.nodes i (flag :: flags)) :
    Returns c [] s (fun nodes out => Item c nodes i flag out) (fun _ => False)
      (select (walk c.provider.emit (c.nodes.length+1)) s i flag) := by
  cases flag with
  | false => exact ⟨_, _, rfl, .refl _, .ok live .skipped⟩
  | true =>
    obtain ⟨out, p, ran, change, report⟩ := walk_total (x := ⟨i⟩) live (valid 0 rfl)
    simp only [select, ↓reduceIte, ran, Option.bind_eq_bind, Option.bind_some]
    cases report with
    | ok next image => exact ⟨_, _, rfl, change, .ok next (.done image)⟩
    | unresolved next bad => exact ⟨_, _, rfl, change, .ok next (.blocked bad)⟩
    | refused safe cause => exact ⟨_, _, rfl, change, .refused safe cause⟩

theorem batchFrom_total (live : Live c [] s) (valid : InRange c.nodes i flags) :
    Returns c [] s (fun ns ys => Items c ns i flags ys) (fun _ => False)
      (batchFrom (walk c.provider.emit (c.nodes.length+1)) s i flags) := by
  induction flags generalizing i s with
  | nil => exact ⟨_, _, rfl, .refl _, .ok live .nil⟩
  | cons flag flags ih =>
    obtain ⟨out, p, ran, change, report⟩ := select_total live valid
    rw [batchFrom, ran, Option.bind_eq_bind, Option.bind_some]
    cases report with
    | refused safe cause => exact ⟨_, _, rfl, change, .refused safe cause⟩
    | unresolved _ impossible => exact False.elim impossible
    | ok next item =>
      obtain ⟨last, t, rest, more, result⟩ := ih next valid.tail
      simp only [rest, Option.bind_eq_bind, Option.bind_some]
      cases result with
      | refused safe cause => exact ⟨_, _, rfl, change.trans more, .refused safe cause⟩
      | unresolved _ impossible => exact False.elim impossible
      | ok opened items =>
        exact ⟨_, _, rfl, change.trans more, .ok opened (.cons (item.grow more.growth) items)⟩

/-- The only failure visible at the batch boundary is a propagated
signature error. -/
inductive BatchResult (c : Context ι) (flags : List Bool) : Except Error Answers → State ι → Prop where
  /-- Every flagged root is answered, including after an unresolved one. -/
  | done {p : State ι} {answers : Answers} (items : Items c p.nodes 0 flags answers) :
      BatchResult c flags (.ok answers) p
  /-- Signature interning prevented batch completion. -/
  | refused {p : State ι} {e : Unsupported} (cause : Refused c p e) :
      BatchResult c flags (.error (.unsupported e)) p

theorem batch_total (valid : Usable provider s) (inside : InRange s.nodes 0 flags) :
    Finishes valid.context s (BatchResult valid.context flags) (batch provider.emit s flags) := by
  obtain ⟨out, p, ran, change, report⟩ := batchFrom_total valid.start inside
  refine ⟨_, _, ran, (Change.cache s _).trans change, report.safe.usable, report.bound, ?_⟩
  cases report with
  | ok _ items => exact .done items
  | unresolved _ impossible => exact False.elim impossible
  | refused _ cause => exact .refused cause

end Blood.Compiler.Infer.Zonk
