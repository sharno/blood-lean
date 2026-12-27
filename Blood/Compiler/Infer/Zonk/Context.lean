import Blood.Compiler.Infer.Zonk.Model
import Blood.Compiler.Infer.Zonk.Blocked
import Blood.Compiler.Infer.Fresh.Concrete
import Blood.Compiler.Infer.Unify.Depth

namespace Blood.Compiler.Infer.Zonk
open Fresh.Source (Unsupported Interner)
open Unify (norm norm_fixed Growth History)
open Fresh (Scoped RefersTo Aligned)

/-- A frozen body has valid substitutions, scoped children and bounded
type IDs. No ordering of physical IDs by dependency is required. -/
structure Body (ns : List Ty) (a : Arena) : Prop where
  /-- All resolution paths exist. -/
  ready : Ready ns a
  /-- Every unbound root has an original diagnostic. -/
  aligned : Aligned a
  /-- Compression keeps the rank bound. -/
  ranked : Ranked a
  /-- Structural dependencies are in range. -/
  scope : Scoped ns
  /-- Binding and child edges together are well founded. -/
  acyclic : Acyclic ns a
  /-- The next append may fail if all IDs have been used. -/
  size : ns.length ≤ 2^32

variable {ns : List Ty} {a b : Arena} {row : Ty}

theorem Body.equivalent (ok : Body ns a) (same : Equivalent a b) : Body ns b := by
  refine ⟨ok.ready.equivalent same, ?_, ok.ranked.equivalent ok.ready.forest same,
    ok.scope, same.acyclic ok.ready ok.acyclic, ok.size⟩
  exact ⟨by rw [same.tys, same.count, ok.aligned.names],
    by rw [same.origins, same.count, ok.aligned.origins]⟩

theorem Body.append (ok : Body ns a) (plain : variableOf row = none)
    (safe : RefersTo ns row) (space : ns.length < 2^32) : Body (ns ++ [row]) a :=
  ⟨Fresh.ConcreteRow.ready ok.ready plain, ok.aligned, ok.ranked, ok.scope.append safe,
    Fresh.ConcreteRow.acyclic ok.ready ok.scope safe ok.acyclic,
    by rw [List.length_append, List.length_singleton]; exact space⟩

/-- A signature operation either rejects before changing the node
vector, returns an existing ID, or publishes exactly the requested row. -/
inductive Publication (ns : List Ty) (row : Ty) : Except Unsupported TypeId → List Ty → Prop where
  /-- A count or layout guard failed. -/
  | refused (e : Unsupported) : Publication ns row (.error e) ns
  /-- An earlier equal row exists. -/
  | hit {t : TypeId} (found : ns[t.index]? = some row) : Publication ns row (.ok t) ns
  /-- A fresh ID still fits in one word. -/
  | added (space : ns.length < 2^32) : Publication ns row (.ok ⟨ns.length⟩) (ns ++ [row])

/-- Link a signature interner with its invariant on the mutable index.
No assumption of unlimited capacity or successful layout checks. -/
structure Provider (ι : Type) where
  /-- Actual call, including its failure channel. -/
  emit : Interner ι
  /-- Receiver and physical rows agree. -/
  valid : List Ty → ι → Prop
  /-- Every legal request can be executed, including rejected requests. -/
  run : ∀ {ns : List Ty} {index : ι} {row : Ty}, valid ns index → ns.length ≤ 2^32 →
    variableOf row = none → RefersTo ns row →
    ∃ answer after ix, emit ns index row = some (answer, after, ix) ∧
      valid after ix ∧ Publication ns row answer after

/-- One batch shares an immutable interpretation of the original
substitution graph even while physical paths and the type table change. -/
structure Context (ι : Type) where
  /-- Original rows. -/
  nodes : List Ty
  /-- Original substitutions and provenance. -/
  arena : Arena
  /-- Input invariants. -/
  body : Body nodes arena
  /-- The same implementation is used for every rebuilt node. -/
  provider : Provider ι

/-- Every call can compress links and grow the table. It cannot
change a substitution, an existing row, a canonical name or a mark. -/
structure Change {ι : Type} (s p : State ι) : Prop where
  /-- All resolved heads and prior rows are preserved. -/
  growth : Growth s.nodes p.nodes s.arena p.arena
  /-- Class membership and root contents are preserved. -/
  same : Equivalent s.arena p.arena
  /-- No insertion before an existing ordinal. -/
  prefixRows : s.nodes <+: p.nodes

variable {ι : Type} {c : Context ι} {s p t : State ι}
  {x y z r : TypeId} {row other : Ty} {stack : List Nat} {i n : Nat} {o : Origin} {v : Var}
  {slot : Slot}

theorem Change.refl (s : State ι) : Change s s :=
  ⟨.refl _ _, .refl _, List.prefix_refl _⟩

theorem Change.trans (one : Change s p) (two : Change p t) : Change s t :=
  ⟨one.growth.trans two.growth, one.same.trans two.same, one.prefixRows.trans two.prefixRows⟩

theorem Change.cache (s : State ι) (m : Memo) : Change s { s with memo := m } :=
  ⟨.refl _ _, .refl _, List.prefix_refl _⟩

theorem Change.lookup (ready : Ready s.nodes s.arena) (same : Equivalent s.arena b) :
    Change s { s with arena := b } :=
  ⟨⟨id, same.resolve ready⟩, same, List.prefix_refl _⟩

/-- Invariants retained on every return, even if the current generation
has to be abandoned after a failed interning request. -/
structure Safe (c : Context ι) (s : State ι) : Prop where
  /-- Reusable body. -/
  body : Body s.nodes s.arena
  /-- Every earlier row is still valid and resolves as before. -/
  growth : Growth c.nodes s.nodes c.arena s.arena
  /-- The implementation may shorten paths. -/
  same : Equivalent c.arena s.arena
  /-- Interner remains synchronized. -/
  index : c.provider.valid s.nodes s.index
  /-- Stamps stay bounded for the next generation. -/
  stamps : s.memo.Valid
  /-- A live generation is never zero. -/
  positive : s.memo.gen ≠ 0
  /-- At least the original rows fit in the memo. -/
  covers : c.nodes.length ≤ s.memo.seen.length

end Blood.Compiler.Infer.Zonk
