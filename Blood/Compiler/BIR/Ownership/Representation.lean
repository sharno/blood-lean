import Blood.Compiler.BIR.Ownership.Program

namespace Blood.Compiler.BIR.Ownership

open Compiler.Ownership (Subject Duties advance beginState Reached At discharge)
open Cleanup (State)

/-- A live register or slot in this fragment has exactly one of these
representations. A vacancy is never accepted as a value. -/
inductive Role where
  /-- A scalar or unit. -/
  | bits
  /-- The unique right to a string or record. -/
  | owner
  /-- A shared handle with a lender. -/
  | loan
  /-- Shared views in declaration order, with physical type and arity. -/
  | views (parent arity : Nat)
deriving DecidableEq

/-- Type of a live value in memory or a plain register. -/
def natural (b : Body) (p : Place) : Option Role := do
  match ← b.typeOf p with
  | .text | .named .. => return .owner
  | .view _ | .slice _ => return .loan
  | .unit | .bool | .int false 64 => return .bits
  | .int .. | .never | .array .. | .mut _ | .closure .. | .float _ |
    .param _ | .tuple _ | .simd .. | .buf _ | .fn .. | .variant .. | .infer _ => none

/-- Temporary text registers distinguish a borrowed read from an
ownership transfer, even though both carry the same type ID. -/
def Storage.role (f : Storage) (b : Body) (p : Place) : Option Role :=
  match p with
  | ⟨.temp i, []⟩ =>
    match f.fn.frames.regs[i]? with
    | some .owned => some .owner
    | some (.borrowed _) => some .loan
    | some .permanent => none
    | some .plain => do
      let ty ← f.fn.code.regs[i]?
      match viewRecord f.physical ty.index with
      | some d => return .views ty.index d.fields.length
      | none => natural b p
    | none => natural b p
  | ⟨.local _, _⟩ => natural b p
  | ⟨.temp _, _ :: _⟩ | ⟨.arena _, _⟩ => none

/-- Check exact contents at an instruction boundary. A register can
become empty after revocation or transfer. -/
def agrees (r : Option Role) : Cell Place → Bool
  | .bits => r == some .bits
  | .owner _ => r == some .owner
  | .loan _ => r == some .loan
  | .hole => true
  | .package (.record parent ids) sources =>
    r == some (.views parent sources.length) && ids.length == sources.length
  | .package .array _ => false

/-- Equality of ownership roles alone would let two unrelated
records exchange their identities. Preserve the exact type ordinal
of every resource as it moves, including during destruction. -/
def provenance (b : Body) (p : Place) : Cell Place → Bool
  | .owner token =>
    (b.typeId p).any fun ty => b.typeId token == some ty
  | .hole | .bits | .loan _ | .package .. => true

/-- Include any private registers used during a drop. -/
def fits (f : Storage) (x : Subject) (s : State) : Bool :=
  s.store.all fun (p, v) => agrees (f.role x.body p) v && provenance x.body p v

namespace Representation

/-- An explicit view drop must end a live handle, even though the more
general lexical scope operation also accepts already vacant slots. -/
def active (s : State) : Op → Bool
  | .scopeEnd ids => ids.all fun id =>
    match s.store.lookup (slot id) with
    | some (.loan lender) => !lender.affected (ending ids)
    | none | some .hole | some .bits | some (.owner _) | some (.package ..) => false
  | .read .. | .fill .. | .pure .. | .call .. | .make .. | .enter _ | .leave _ |
    .bind .. | .closure .. | .invoke .. | .intrinsic .. => true

/-- The representation test observes each step without changing it. -/
def inspect (f : Storage) (x : Subject) (s : State) (op : Op) : Option State :=
  (advance x s op).filter fun t => fits f x t && active s op

/-- Check the input too, including for empty blocks. -/
def block (f : Storage) (x : Subject) (blk : Block) (s : State) : Option State :=
  if fits f x s then blk.ops.foldlM (inspect f x) s else none

/-- A second judgment over exactly the same states. -/
abbrev Valid (f : Storage) (x : Subject) (duty : Duties) :=
  Flow x.body (block f x) (beginState x) (discharge x duty)

variable {f : Storage} {x : Subject} {duty : Duties} {s t u : State}
  {ops : List Op} {pc i : Nat} {blk : Block} {trace : List Op}

/-- Replay the proposed invariant with the representation judgment.
There is no second search or independent choice of branch states. -/
def certify (f : Storage) (v : Compiler.Ownership.Verified x duty) : Option (Valid f x duty) :=
  let p : Routed := ⟨x.body, v.flow.routed⟩
  if ok : Graph.validate p.code (block f x) (fun _ => true) v.flow.cert
      (p.first p.entry) (beginState x) then
    some ⟨v.flow.routed, v.flow.cert, ok, v.flow.outputs⟩
  else none

theorem uncheck (start : fits f x s = true)
    (ran : ops.foldlM (inspect f x) s = some t) :
    ops.foldlM (advance x) s = some t ∧ fits f x t = true := by
  induction ops generalizing s with
  | nil => cases ran; exact ⟨rfl, start⟩
  | cons op rest ih =>
    rw [List.foldlM_cons] at ran ⊢
    obtain ⟨_, check, tail⟩ := Option.bind_eq_some_iff.mp ran
    have both := Option.filter_eq_some_iff.mp check
    obtain ⟨done, good⟩ := ih (Bool.and_eq_true_iff.mp both.2).1 tail
    exact ⟨Option.bind_eq_some_iff.mpr ⟨_, both.1, done⟩, good⟩

theorem replay (valid : Valid f x duty) (ran : At x pc s) :
    Arrives x.body (block f x) (beginState x) pc s := by
  induction ran with
  | entry => exact .entry
  | follow _ found done edge ih =>
    obtain ⟨_, _, hit, inspectAll⟩ := valid.progress ih
    cases hit.symm.trans found
    have ok := inspectAll
    simp only [block] at ok
    split at ok <;> try contradiction
    rename_i start
    cases (uncheck start ok).1.symm.trans (Option.filter_eq_some_iff.mp done).1
    exact .follow ih hit inspectAll edge

/-- Every cut of every execution, even inside one replacing store. -/
theorem preserved (v : Compiler.Ownership.Verified x duty) (valid : Valid f x duty)
    (ran : Reached x trace pc i s) : fits f x s = true := by
  obtain ⟨_, _, _, _, entered, found, splitOps, _, prefixRan⟩ := ran.located v
  obtain ⟨_, _, hit, checked⟩ := valid.progress (replay valid entered)
  cases hit.symm.trans found
  simp only [block, splitOps, List.foldlM_append] at checked
  split at checked <;> try contradiction
  rename_i start
  obtain ⟨_, done, _⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨same, good⟩ := uncheck start done
  cases same.symm.trans prefixRan
  exact good

/-- A drop checked against the representation invariant can never
expire the same handle twice without first installing a new one. -/
theorem can_end (v : Compiler.Ownership.Verified x duty) (valid : Valid f x duty)
    (ran : Reached x trace pc i s) (found : x.body.blocks[pc]? = some blk)
    {id : Nat} (hit : blk.ops[i]? = some (.scopeEnd [id])) :
    ∃ lender, s.store.lookup (slot id) = some (.loan lender) ∧
      lender.affected (ending [id]) = false := by
  obtain ⟨_, _, _, entered, part, _, prefixRan⟩ := (ran.located v).before found hit
  obtain ⟨_, _, atPC, check⟩ := valid.progress (replay valid entered)
  cases atPC.symm.trans found
  simp only [block, part, List.foldlM_append] at check
  split at check <;> try contradiction
  rename_i start
  obtain ⟨_, done, more⟩ := Option.bind_eq_some_iff.mp check
  cases (uncheck start done).1.symm.trans prefixRan
  rw [List.foldlM_cons] at more
  obtain ⟨_, inspected, _⟩ := Option.bind_eq_some_iff.mp more
  have live := (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp inspected).2).2
  simp only [active, List.all_cons, List.all_nil, Bool.and_true] at live
  split at live <;> try contradiction
  exact ⟨_, by assumption, by simpa using live⟩

theorem checkedPlace {p : Place} {value : Cell Place} (ok : fits f x s = true)
    (hit : s.store.lookup p = some value) :
    agrees (f.role x.body p) value = true ∧ provenance x.body p value = true := by
  obtain ⟨_, _, eq, _⟩ := List.lookup_eq_some_iff.mp hit
  have member : (p, value) ∈ s.store := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_self ..)
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ member)

theorem atPlace {p : Place} {value : Cell Place} (ok : fits f x s = true)
    (hit : s.store.lookup p = some value) : agrees (f.role x.body p) value = true :=
  (checkedPlace ok hit).1

theorem identity_type {p token : Place} (ok : fits f x s = true)
    (hit : s.store.lookup p = some (.owner token)) :
    ∃ ty, x.body.typeId p = some ty ∧ x.body.typeId token = some ty := by
  simpa only [provenance, Option.any_eq_true, beq_iff_eq] using (checkedPlace ok hit).2

theorem owner {p : Place} {value : Cell Place} (ok : fits f x s = true)
    (expected : f.role x.body p = some .owner) (hit : Store.fetch p s.store = some value) :
    ∃ token, value = .owner token := by
  obtain ⟨whereAt, present⟩ := Option.filter_eq_some_iff.mp hit
  have rep := atPlace ok whereAt
  rw [expected] at rep
  cases value with
  | owner => exact ⟨_, rfl⟩
  | «package» shape _ => cases shape <;> contradiction
  | bits | hole | loan => contradiction

theorem borrowed {p : Place} {value : Cell Place} (ok : fits f x s = true)
    (expected : f.role x.body p = some .loan) (hit : Store.fetch p s.store = some value) :
    ∃ lender, value = .loan lender := by
  obtain ⟨whereAt, present⟩ := Option.filter_eq_some_iff.mp hit
  have rep := atPlace ok whereAt
  rw [expected] at rep
  cases value with
  | loan => exact ⟨_, rfl⟩
  | «package» shape _ => cases shape <;> contradiction
  | bits | hole | owner => contradiction

end Representation

end Blood.Compiler.BIR.Ownership
