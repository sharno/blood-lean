import Blood.Prove.Numeric.Control.Build
import Blood.Prove.Numeric.Contract

namespace Blood.Prove.Numeric.Control
open Blood.Surface (Expr Arms Args)

/-- Source is linked only against names visible at its declaration.
There is no recursion, and a name cannot be redefined. -/
def lowerWith (buildBody : Library → (h : Header) → Expr → Option h.Body)
    (lib : Library) (tree : Surface.Function) : Option Procedure := do
  let h ← header tree
  guard (!lib.any (·.header.name == h.name))
  -- The declared call names suffice. Removing unrelated procedures also
  -- bounds the size of the environment carried by closed evaluations.
  let visible := (imports lib tree).2.filterMap id
  return ⟨h, ← buildBody visible h tree.body⟩

/-- Use the typed control-flow elaborator on each declaration. -/
def lower := lowerWith block

/-- Extract a typed implementation from a complete declaration. -/
def read (lib : Library) (h : Header) (src : String) : Option h.Body := do
  let p ← lower lib (← Surface.parse src)
  if same : p.header = h then return same ▸ p.body
  else none

/-- Append the declaration to the current public environment. -/
def link (lib : Library) (src : String) : Option Library :=
  ((Surface.parse src).bind (lower lib)).map (· :: lib)

/-- A closed collection of value functions extended with block procedures. -/
structure Module where
  /-- A prelude checked by the ordinary expression elaborator. -/
  values : List String
  /-- Definitions accepting local assignments and block returns. -/
  blocks : List String

/-- Both phases start with source text. Every definition can depend
only on earlier entries. -/
def Module.load (m : Module) : Option Library :=
  (build m.values).bind (m.blocks.foldlM link)

/-- Execute one typed entry point after loading the complete source. -/
def Module.execute (m : Module) (h : Header) (args : Frame h.params) : Option h.result.Value :=
  m.load.bind (invokeEntry · h args)

variable {lib other : Library} {src : String} {m : Module} {p : Procedure}

theorem link_eq {h : Header} {body : h.Body} (ok : read lib h src = some body) :
    link lib src = some (⟨h, body⟩ :: lib) := by
  obtain ⟨tree, parsed, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨decl, code⟩, typed, same⟩ := Option.bind_eq_some_iff.mp rest
  simp only at same
  split at same
  · rename_i eq
    subst decl
    cases same
    rw [link, parsed, Option.bind_some, typed]
    rfl
  · contradiction

theorem relink {tree : Surface.Function} (ok : link lib src = some (p :: lib))
    (parsed : Surface.parse src = some tree) (same : imports other tree = imports lib tree) :
    link other src = some (p :: other) := by
  have fresh := (Prod.mk.inj same).1
  have eq (fn) : lowerWith fn other tree = lowerWith fn lib tree := by
    unfold lowerWith
    cases h : header tree with
    | none => rfl
    | some hd =>
      rw [h, Option.map_some, Option.map_some] at fresh
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.inj fresh, same]
  simp only [link, parsed, Option.bind_some, lower, eq, Option.map_eq_some_iff,
    List.cons.injEq, and_true] at ok ⊢
  exact ok

theorem link_unique (before : Unique lib) (ok : link lib src = some other) : Unique other := by
  obtain ⟨proc, compiled, rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨_, _, typed⟩ := Option.bind_eq_some_iff.mp compiled
  obtain ⟨h, _, rest⟩ := Option.bind_eq_some_iff.mp typed
  obtain ⟨_, test, result⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨code, _, eq⟩ := Option.bind_eq_some_iff.mp result
  cases eq
  refine List.nodup_cons.mpr ⟨?_, before⟩
  simp only [guard, Bool.not_eq_true'] at test
  split at test
  · rename_i valid
    intro member
    obtain ⟨p, present, same⟩ := List.mem_map.mp member
    exact List.any_eq_false.mp valid p present (beq_iff_eq.mpr same)
  · contradiction

theorem unique (linked : m.load = some lib) : Unique lib := by
  obtain ⟨initial, ok, rest⟩ := Option.bind_eq_some_iff.mp linked
  suffices ∀ (rows : List String) (env : Library), Unique env →
      rows.foldlM link env = some lib → Unique lib from this _ _ (build_unique ok) rest
  intro rows
  induction rows with
  | nil =>
    intro env good same
    simp only [List.foldlM_nil, pure, Option.some.injEq] at same
    exact same ▸ good
  | cons src rows ih =>
    intro env good input
    rw [List.foldlM_cons] at input
    obtain ⟨next, new, more⟩ := Option.bind_eq_some_iff.mp input
    exact ih next (link_unique good new) more

theorem execute_eq (linked : m.load = some lib)
    (found : lib.find? (·.header.name == p.header.name) = some p)
    (args : Frame p.header.params) :
    m.execute p.header args = p.body args := by
  simp [Module.execute, linked, invokeEntry, found]

theorem execute_member (linked : m.load = some lib) (member : p ∈ lib)
    (args : Frame p.header.params) :
    m.execute p.header args = p.body args :=
  execute_eq linked ((unique linked).lookup member) args

theorem sound {h : Header} (linked : m.load = some lib) (preserves : Preserves lib)
    (known : h ∈ lib.map Procedure.header) {args : Frame h.params}
    (valid : ValidFrame h.params args) :
    ∃ result, m.execute h args = some result ∧ h.result.Valid result := by
  obtain ⟨q, member, rfl⟩ := List.mem_map.mp known
  rw [execute_member linked member]
  exact preserves q member _ valid

/-- Add a declaration without evaluating the source of its dependencies
again. The earlier module remains callable in the same order. -/
def Module.append (m : Module) (src : String) : Module :=
  ⟨m.values, m.blocks ++ [src]⟩

theorem Module.load_append {after : Library} (ready : m.load = some lib)
    (new : link lib src = some after) : (m.append src).load = some after := by
  obtain ⟨earlier, built, first⟩ := Option.bind_eq_some_iff.mp ready
  simp only [append, load, built, Option.bind_some, List.foldlM_append, first,
    Option.bind_eq_bind, List.foldlM_cons, new, List.foldlM_nil]
  rfl

end Blood.Prove.Numeric.Control
