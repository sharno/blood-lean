import Blood.Compiler.Infer.Intern.Insert

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}
variable {tail : List UInt64}

/-- The physical placement loop reads the current row from two
parallel columns. It takes the same path as an ordinary lookup. -/
def Frame.placeAt (f : Frame) (id : TypeId) : Option Buckets := do
  let h ← f.hashes[id.index]?
  let row ← f.nodes[id.index]?
  let answer ← f.probe ⟨row, h⟩
  return place f.buckets id answer

/-- Backfill and rehash can both read past the indexed prefix. None
of those extra entries supplies a candidate to the current search. -/
theorem Index.extension (ok : Index hash nodes bs) :
    Keeps (table hash nodes bs) ⟨nodes ++ more, nodes.map hash ++ tail, bs⟩ := by
  refine ⟨rfl, ?_⟩
  intro i id cand
  have inside := ok.range cand
  exact ⟨cand, List.getElem?_append_left (by simpa), List.getElem?_append_left inside⟩

theorem Index.physical (ok : Index hash nodes bs)
    (ran : (table hash nodes bs).probe q = some answer) :
    (Frame.mk (nodes ++ more) (nodes.map hash ++ tail) bs).probe q = some answer := by
  cases answer with
  | found => exact ok.extension.found ran
  | gap =>
    apply ok.extension.probe _ ran
    intro j atGap
    have ends := read_stop atGap
    rw [ends.1]
    exact gap_read (f := ⟨nodes ++ more, nodes.map hash ++ tail, bs⟩) ends.2 q

/-- The next physical node and its cached hash are present. Any
suffix beyond them is unconstrained. -/
theorem Index.placeAt (ok : Index hash nodes bs) (room : nodes.length < bs.length)
    (row : Ty) (more : List Ty) (tail : List UInt64) :
    let f := Frame.mk (nodes ++ row :: more) (nodes.map hash ++ hash row :: tail) bs
    ∃ after, f.placeAt ⟨nodes.length⟩ = some after ∧ after.length = bs.length ∧
      Index hash (nodes ++ [row]) after := by
  obtain ⟨a, ran, _⟩ := ok.search room row
  have physical := ok.physical (more := row :: more) (tail := hash row :: tail) ran
  refine ⟨_, ?_, ?_, ok.place ran⟩
  · dsimp only [Frame.placeAt]
    have cached : (nodes.map hash ++ hash row :: tail)[nodes.length]? = some (hash row) := by
      rw [List.getElem?_append_right (by simp)]
      simp
    have node : (nodes ++ row :: more)[nodes.length]? = some row := by simp
    simp only [cached, node, Option.bind_eq_bind, Option.bind_some]
    rw [key] at physical
    rw [physical]
    rfl
  · cases a <;> simp [Intern.place]

end Blood.Compiler.Infer.Intern
