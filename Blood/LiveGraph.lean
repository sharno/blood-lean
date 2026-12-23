import Blood.Cycles

/-! A schedule observes borrowed values on entry to their use sites. Each
holder can refer to many possible lenders. Liveness flows backwards over
the same edges that propagate the ownership invariant forwards. -/
namespace Blood.Moves
open Graph

/-- A set of holders before each graph instruction. -/
abbrev Sites (n m : Nat) := Fin n → List (Fin m)

/-- Possible lender paths for each of the incoming holders. -/
abbrev Loans (m : Nat) := Fin m → List Path

variable {n m : Nat}

/-- The values required after this instruction. At a branch either
successor may need the value, even if the other arm exits immediately. -/
def after (live : Sites n m) : Block Op n → List (Fin m)
  | .act _ next => live next
  | .branch a b => live a ++ live b
  | .exit _ | .trap => []

/-- All uses must be live. Every successor demand propagates backwards, and
its entire set of possible lenders must survive the instruction. -/
def validateLoans (p : Code Op n) (loans : Loans m) (uses live : Sites n m) : Bool :=
  (List.finRange n).all fun pc =>
    (uses pc).all (fun id => decide (id ∈ live pc)) &&
    (after live (p pc)).all fun id =>
      decide (id ∈ live pc) &&
      match p pc with
      | .act op _ => (loans id).all fun path => avoids path op.targets
      | .branch .. | .exit _ | .trap => true

/-- Propagate uses over at most `n` edges, deduplicating demands at each join.
The resulting proposal still goes through the independent validation pass. -/
def inferLive (p : Code Op n) (uses : Sites n m) : Sites n m :=
  let sets := (List.range n).foldl (fun prev _ =>
    Vector.ofFn fun pc => (uses pc ++ after prev.get (p pc)).eraseDups) (Vector.ofFn uses)
  sets.get

variable {p : Code Op n} {uses live : Sites n m} {loans : Loans m} {id : Fin m}
  {entry pc : Fin n} {input st : Frame Nat} {path : Path}

private theorem live_at (ok : validateLoans p loans uses live = true)
    (used : id ∈ uses pc) : id ∈ live pc := by
  simp only [validateLoans, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact (ok pc (List.mem_finRange pc)).1 id used

/-- The observation through every live loan agrees with its entry value.
Only a point that can still reach an observation needs that guarantee. -/
theorem stable_live (ok : validateLoans p loans uses live = true)
    (ran : Reach p step entry input pc st) (needed : id ∈ live pc)
    (listed : path ∈ loans id) : st.root.observe path = input.root.observe path := by
  simp only [validateLoans, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  induction ran with
  | start => rfl
  | @more prev before next out _ edge ih =>
    have demand := (ok prev (List.mem_finRange prev)).2 id
    cases edge with
    | act block ran =>
      simp only [block, after, List.all_eq_true] at demand
      exact (step_stable ((demand needed).2 path listed) ran).trans (ih (demand needed).1)
    | yes block =>
      simp only [block, after] at demand
      exact ih (demand (List.mem_append_left _ needed)).1
    | no block =>
      simp only [block, after] at demand
      exact ih (demand (List.mem_append_right _ needed)).1

/-- A real read from an incoming holder sees its original value even across
joins, back edges and an arbitrary number of partial moves. -/
theorem observe_use (ok : validateLoans p loans uses live = true)
    (ran : Reach p step entry input pc st) (used : id ∈ uses pc)
    (listed : path ∈ loans id) {v : Value} (read : input.root.observe path = some v) :
    st.root.observe path = some v :=
  (stable_live ok ran (live_at ok used) listed).trans read

/-- Combine a returning call with cyclic control flow in its caller. All
incoming loans are checked together and can have different last uses. -/
theorem returned_in_loop {fns k : Nat} {bodies : Views fns k} {claims : Origins fns k}
    {f : Fin fns} {args : Fin k → Path} {mem : Owner → Value} {addr : Address} {v : Value}
    {cert : Certificate (Frame Unit) n}
    (origins : validateOrigins bodies claims = true)
    (initial : input.root.snapshot = some (mem .caller))
    (returned : Returns bodies mem 0 (incoming args) (bodies f) addr v)
    (placed : loans id = lenders (claims f) args)
    (moves : Graph.validate p step Frame.ready cert entry input.erase = true)
    (ok : validateLoans p loans uses live = true) (ran : Reach p step entry input pc st) :
    Progress p step Frame.ready pc st ∧ Preserves input st ∧
      (id ∈ uses pc → st.root.observe addr.path = some v) := by
  obtain ⟨safe, kept⟩ := cycles_safe moves ran
  refine ⟨safe, kept, fun used => ?_⟩
  obtain ⟨_, listed, read⟩ := no_frame_escape origins returned
  exact observe_use ok ran used (placed.symm ▸ listed) (by rw [Tree.observe, initial]; exact read)

end Blood.Moves
