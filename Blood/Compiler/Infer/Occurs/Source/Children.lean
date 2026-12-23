import Blood.Compiler.Infer.Occurs.Source.Frame

namespace Blood.Compiler.Infer.Occurs.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind dropBindings inject
  repeatMatch repeatIndex resume)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

variable {lib : Library}

theorem enumerate (linked : Implements lib) (n : Nat) (f : Frame) (i : Nat) (cur : TypeId)
    {row : Ty} (hit : f.nodes[cur.index]? = some row) {s : State} {budget : Nat}
    {front rest : List Nat} (part : row.children = front ++ rest)
    (enough : rest.length ≤ budget) (fits : row.children.length < 2^64)
    (room : s.scratch.work.length + rest.length < 2^64) :
    repeatMatch (testChild lib) (runChild lib n) budget (f.enum s i cur front.length) =
      some (.normal, f.enum ⟨s.arena, s.scratch.enqueue (rest.map TypeId.mk)⟩ i cur
        row.children.length) := by
  induction rest generalizing s budget front with
  | nil =>
    have done : row.children = front := by simpa using part
    cases budget <;> simp [repeatMatch, test_exact linked f _ _ _ _ hit, done, Scratch.enqueue]
  | cons x rest ih =>
    have item : row.children[front.length]? = some x := by
      rw [part, List.getElem?_append_right (Nat.le_refl _)]
      simp
    cases budget with
    | zero => simp at enough
    | succ budget =>
      have valid : front.length + 1 < 2^64 := by
        rw [part, List.length_append, List.length_cons] at fits
        omega
      have large : s.scratch.work.length + 1 < 2^64 := by
        rw [List.length_cons] at room
        omega
      rw [repeatMatch, test_exact linked f _ _ _ _ hit, item]
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [resume, runChild_exact lib n f _ _ _ _ _ large valid]
      have next := ih (s := ⟨s.arena, s.scratch.enqueue [⟨x⟩]⟩) (front := front ++ [x])
        (budget := budget) (by simpa using part) (Nat.le_of_succ_le_succ enough)
        (by simp [Scratch.enqueue] at room ⊢; omega)
      simpa [Scratch.enqueue] using next

/-- The inner while appends exactly the ordered children with no
deduplication. Its budget is the number of successful child lookups. -/
theorem children_exact (linked : Implements lib) (n : Nat) (f : Frame) (i : Nat) (cur : TypeId)
    {row : Ty} (hit : f.nodes[cur.index]? = some row) (s : State) (enough : row.children.length ≤ n)
    (room : s.scratch.work.length + row.children.length < 2^64) :
    children.run (runtime lib) n (f.enum s i cur 0) =
      some (.normal, f.enum ⟨s.arena, s.scratch.enqueue (row.children.map TypeId.mk)⟩ i cur
        row.children.length) := by
  rw [children_eval]
  exact enumerate linked n f i cur hit (front := []) (rest := row.children) rfl enough (by omega) room

end Blood.Compiler.Infer.Occurs.Source
