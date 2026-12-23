import Blood.Compiler.Own.Vacancies.Program.Execute

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

/-- Any two slabs tables differing just at the selected block share
these surroundings. Neither loop can affect the other block rows. -/
structure Frame where
  /-- Earlier blocks. -/
  front : List (List Row)
  /-- Later blocks. -/
  back : List (List Row)
  /-- Incoming list from the edge. -/
  src : List Row
  /-- First incoming edge, independent of whether the source is empty. -/
  initial : Bool

/-- Focus on one position without assuming it is zero. -/
def Frame.blocks (f : Frame) (xs : List Row) := f.front ++ xs :: f.back

/-- The argument environment at a call boundary. -/
def Frame.args (f : Frame) (xs : List Row) : Environment Value joinArgs :=
  (f.blocks xs, f.front.length, f.src, f.initial, ())

theorem get_boundary {α : Type} (before : List α) (x : α) (after : List α) :
    (before ++ x :: after)[before.length]? = some x := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem set_boundary {α : Type} (before : List α) (x y : α) (after : List α) :
    (before ++ x :: after).set before.length y = before ++ y :: after := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self]
  rfl

theorem Frame.read (f : Frame) (xs : List Row) : (f.blocks xs)[f.front.length]? = some xs :=
  get_boundary ..

theorem Frame.modify (f : Frame) (xs : List Row) (op : List Row → Option (List Row)) :
    modifyBlock (f.blocks xs) f.front.length op = (op xs).map f.blocks := by
  unfold modifyBlock
  rw [f.read]
  cases h : op xs <;> simp [h, Frame.blocks]

/-- The borrowed closure stops at the first key comparison that succeeds. -/
theorem any_same (xs : List Row) (k : Key) :
    (xs.anyM fun v => some (v.key == k)) = some (contains xs k) :=
  List.anyM_pure (m := Option) (p := fun v : Row => v.key == k)

/-- Both passes append only a missing witness. The initial pass clones
its input, while the last pass constructs a row with an adjusted flag. -/
structure Appends {σ : Type} (run : Row → σ → Prove.Source.Typed.Control.Outcome σ Bool)
    (state : List Row → Bool → σ) (prior : List Row) (adjust : Row → Row) : Prop where
  /-- No writes on a duplicate. The initial loop falls through, the later one continues. -/
  hit : ∀ xs, prior <+: xs → ∀ flag v, contains xs (adjust v).key = true →
    run v (state xs flag) = some (.normal, state xs flag) ∨
    run v (state xs flag) = some (.skip, state xs flag)
  /-- A fresh witness is appended exactly once. -/
  miss : ∀ xs, prior <+: xs → xs.length + 1 < 2^64 →
    ∀ flag v, contains xs (adjust v).key = false →
    run v (state xs flag) = some (.normal, state (xs ++ [adjust v]) true)

theorem Appends.loop {σ : Type} {run : Row → σ → Prove.Source.Typed.Control.Outcome σ Bool}
    {state : List Row → Bool → σ} {prior : List Row} {adjust : Row → Row}
    (ok : Appends run state prior adjust) (xs src : List Row) (flag : Bool)
    (pre : prior <+: xs) (room : xs.length + src.length < 2^64) :
    forList run src (state xs flag) = some (.normal, state (merge xs (src.map adjust))
      (flag || decide (merge xs (src.map adjust) ≠ xs))) := by
  induction src generalizing xs flag with
  | nil => simp [forList, merge]
  | cons v vs ih =>
    rw [List.length_cons] at room
    rw [forList, List.map_cons]
    have step : merge xs (adjust v :: vs.map adjust) =
        merge (insert xs (adjust v)) (vs.map adjust) := rfl
    rw [step]
    cases hit : contains xs (adjust v).key with
    | true =>
      have same : insert xs (adjust v) = xs := by simp [insert, hit]
      rw [same]
      rcases ok.hit xs pre flag v hit with done | done <;>
        rw [done] <;> exact ih xs flag pre (by omega)
    | false =>
      have new : insert xs (adjust v) = xs ++ [adjust v] := by simp [insert, hit]
      have more : merge (xs ++ [adjust v]) (vs.map adjust) ≠ xs := by
        have := (merge_prefix (xs ++ [adjust v]) (vs.map adjust)).length_le
        simp at this
        intro eq
        rw [eq] at this
        omega
      rw [new, ok.miss xs pre (by omega) flag v hit]
      have stepPre := pre.trans (List.prefix_append xs [adjust v])
      simpa [resume, more] using ih (xs ++ [adjust v]) true stepPre (by simp; omega)

end Blood.Compiler.Own.Vacancies.Program
