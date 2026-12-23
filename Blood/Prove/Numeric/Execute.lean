import Blood.Prove.Numeric.Elab

namespace Blood.Prove.Numeric

/-- Run a function in a linked library. An unknown name or mismatched
signature leaves the invocation undefined. -/
def invokeEntry (lib : Library) (h : Header) (frame : Frame h.params) :
    Option h.result.Value := do
  let proc ← lib.find? (·.header.name == h.name)
  if same : proc.header = h then
    let body : h.Body := same ▸ proc.body
    body frame
  else none

/-- Run an entry point of a closed group of source definitions. -/
def execute (texts : List String) (h : Header) (frame : Frame h.params) :
    Option h.result.Value :=
  (build texts).bind (invokeEntry · h frame)

/-- Reduction to the verified implementation of a particular entry point. -/
theorem execute_eq {texts : List String} {lib : Library} {proc : Procedure}
    (linked : build texts = some lib)
    (entry : lib.find? (·.header.name == proc.header.name) = some proc)
    (args : Frame proc.header.params) :
    execute texts proc.header args = proc.body args := by
  simp [execute, invokeEntry, linked, entry]

/-- No two procedures in the given environment have the same name. -/
def Unique (lib : Library) : Prop := (lib.map (·.header.name)).Nodup

private theorem fresh {lib : Library} {decl : Surface.Function} {proc : Procedure}
    (ok : elaborate lib decl = some proc) :
    proc.header.name ∉ lib.map (·.header.name) := by
  unfold elaborate elaborateAt at ok
  obtain ⟨h, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, guarded, body⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨code, _, eq⟩ := Option.bind_eq_some_iff.mp body
  cases eq
  simp only [guard, Bool.not_eq_true'] at guarded
  split at guarded
  · rename_i valid
    intro member
    obtain ⟨other, inLib, same⟩ := List.mem_map.mp member
    exact List.any_eq_false.mp valid other inLib (beq_iff_eq.mpr same)
  · contradiction

theorem link_unique {lib out : Library} {text : String} (before : Unique lib)
    (ok : link lib text = some out) : Unique out := by
  obtain ⟨decl, _, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨proc, compiled, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  exact List.nodup_cons.mpr ⟨fresh compiled, before⟩

theorem build_unique {texts : List String} {lib : Library} (ok : build texts = some lib) :
    Unique lib := by
  suffices ∀ start, Unique start → texts.foldlM link start = some lib → Unique lib from
    this [] (by simp [Unique]) ok
  clear ok
  induction texts with
  | nil =>
    intro start unique eq
    simp only [List.foldlM_nil, pure, Option.some.injEq] at eq
    exact eq ▸ unique
  | cons text rest ih =>
    intro start unique eq
    rw [List.foldlM_cons] at eq
    obtain ⟨next, linked, more⟩ := Option.bind_eq_some_iff.mp eq
    exact ih next (link_unique unique linked) more

theorem Unique.lookup {lib : Library} {p : Procedure} (unique : Unique lib)
    (member : p ∈ lib) : lib.find? (·.header.name == p.header.name) = some p := by
  obtain ⟨before, after, rfl⟩ := List.mem_iff_append.mp member
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨by simp, before, after, rfl, ?_⟩
  intro q prior
  unfold Unique at unique
  rw [List.map_append, List.map_cons, List.nodup_append] at unique
  have neq := unique.2.2 q.header.name (List.mem_map.mpr ⟨q, prior, rfl⟩)
    p.header.name (List.mem_cons_self ..)
  simp [neq]

/-- Every member is a valid entry point. Uniqueness follows from the
loader, so an earlier matching name cannot shadow this procedure. -/
theorem execute_member {texts : List String} {lib : Library} {proc : Procedure}
    (linked : build texts = some lib) (member : proc ∈ lib)
    (args : Frame proc.header.params) :
    execute texts proc.header args = proc.body args :=
  execute_eq linked ((build_unique linked).lookup member) args

/-- A total numeric library may intentionally return an empty option.
No primitive fails in any of its procedures on any typed argument. -/
def Total (lib : Library) : Prop :=
  ∀ proc ∈ lib, ∀ args, (proc.body args).isSome

theorem execute_total {texts : List String} {lib : Library} {h : Header}
    (linked : build texts = some lib) (total : Total lib)
    (known : h ∈ lib.map Procedure.header) (args : Frame h.params) :
    ∃ result, execute texts h args = some result := by
  obtain ⟨proc, member, rfl⟩ := List.mem_map.mp known
  rw [execute_member linked member]
  exact Option.isSome_iff_exists.mp (total proc member args)

end Blood.Prove.Numeric
