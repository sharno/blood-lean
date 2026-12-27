import Blood.Compiler.Infer.Zonk.Repeat
import Blood.Compiler.Infer.Zonk.Signature

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}
open Unify (Fits Signatures trailBound)
variable {provider : Provider ι} {original : Occurs.State} {ns : List Ty} {m : Memo}
  {ix : ι} {sigs : Signatures} {rel : Types.Rel}

/-- A solved inference table supplies all substitution hypotheses. The
remaining obligations concern physical edges and the two added caches. -/
theorem Usable.from_solver (ok : Fresh.Valid ns original) (scope : Scoped ns)
    (size : ns.length ≤ 2^32) (index : provider.valid ns ix) (memo : m.Valid) :
    Usable provider ⟨original.arena, ns, ix, m⟩ :=
  ⟨⟨ok.ready, ok.aligned, ok.ranked, scope, ok.acyclic, size⟩, index, memo⟩

/-- The previous occurs-check scratch area can be reused separately
from the generations consumed during finalization. -/
def State.resume (s : State ι) (scratch : Occurs.Scratch) : Occurs.State :=
  ⟨s.arena, scratch⟩

/-- No extra trail capacity is needed. When a mark is open, even
compression is disabled. Otherwise the journal remains empty. -/
theorem Change.resume {scratch : Occurs.Scratch}
    (change : Change s p) (before : Fresh.Valid s.nodes (s.resume scratch))
    (after : Usable provider p) (edges : 1 + Occurs.edges p.nodes < 2^64) :
    Fresh.Valid p.nodes (p.resume scratch) := by
  have ok := after.body
  have count := Fresh.count ok.ready
  have size := ok.size
  have clean : p.arena.table.Clean := by
    intro closed
    rw [change.same.undo]
    exact before.clean (change.same.marks.symm.trans closed)
  refine ⟨⟨⟨ok.ready, ok.ranked, before.stamps, ok.acyclic⟩,
    ⟨⟨by simp only [State.resume]; omega, edges⟩, ?_⟩, clean, ?_⟩, ok.aligned⟩
  · change trailBound p.arena < 2^64
    by_cases closed : s.arena.table.marks = []
    · have limit := Unify.trailBound_le p.arena
      rw [clean (change.same.marks.trans closed), List.length_nil] at limit
      omega
    · rw [change.same.marked closed]
      exact before.limits.trail
  · change p.arena.table.marks.length + 1 < 2^64
    rw [change.same.marks]
    exact before.mark

/-- No previously solved equation is lost, including directional ones. -/
theorem Change.keeps (change : Change s p) (fit : Fits s.nodes sigs s.arena rel x y) :
    Fits p.nodes sigs p.arena rel x y := change.growth.fits fit

/-- A successful finalization yields a type with no holes and agrees
with the original root in the unifier's exact mode. -/
theorem exact_result (valid : Usable provider s) (inside : x.index < s.nodes.length)
    (ran : single provider.emit s x = some (.ok y, p)) :
    Closed p.nodes y ∧ Solved s.nodes s.arena x ∧
    (∀ sigs, Fits p.nodes sigs p.arena .exact x y) ∧
    p.nodes.length ≤ 2 * s.nodes.length ∧ Change s p ∧ Usable provider p := by
  obtain ⟨out, post, run, change, ok, bound, answer⟩ := single_total valid inside
  rw [ran] at run
  cases run
  cases answer with
  | done image => exact ⟨image.closed, image.solved, image.fits change.growth, bound, change, ok⟩

/-- A completed batch is complete at every requested root, even
when an earlier position reports an unresolved variable. -/
theorem Items.complete {answers : Answers} {flags : List Bool} (items : Items c ns 0 flags answers)
    (wanted : flags[i]? = some true) :
    (∃ y, answers[i]? = some (some y)) ↔ Solved c.nodes c.arena ⟨i⟩ := by
  obtain ⟨out, found, item⟩ := items.lookup i wanted
  rw [Nat.zero_add] at item
  cases item with
  | done image => exact ⟨fun _ => image.solved, fun _ => ⟨_, found⟩⟩
  | blocked first =>
    rw [found]
    exact ⟨by simp, fun solved => False.elim (first.not_solved solved)⟩

end Blood.Compiler.Infer.Zonk
