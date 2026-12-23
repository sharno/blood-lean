import Blood.Compiler.Own.Raw.Source.Eval

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

/-- Declared parameters after the mutable tree. -/
abbrev rootArgs : language.Scope := [("root", .root)]

/-- Scope after capturing the raw u32 index and its typed id. -/
abbrev allocated : language.Scope :=
  ("id", .pathId) :: ("raw", .word) :: ("tree", .mutTree) :: rootArgs

/-- The root literal relies on the default for linear_enum_ancestor. -/
def rootRecord : Record allocated :=
  ⟨read "root", .lit .steps, .lit .absent, .lit .no, .lit .no, .lit .no, none,
    .lit .zero, .lit .zero⟩

/-- Only the appropriate sparse column is changed on each branch. -/
def recordRoot : Effect allocated :=
  .byRoot (read "root")
    (.bind "i" (.one .localIndex (read "local")) <|
      .seq (.grow (tree (by decide)) .locals (.two .add (read "i") (.lit .one64)) (.lit .missing))
        (.slot (tree (by decide)) .locals (read "i") (read "raw")))
    (.bind "i" (.one .tempIndex (read "temp")) <|
      .seq (.grow (tree (by decide)) .temps (.two .add (read "i") (.lit .one64)) (.lit .missing))
        (.slot (tree (by decide)) .temps (read "i") (read "raw")))
    (.arena (tree (by decide)) (read "raw"))

/-- All miss-path actions in their original order. -/
def installRoot : Body allocated :=
  .act (.pushPath (tree (by decide)) rootRecord) <|
  .act (.pushList (tree (by decide)) (.lit .ids)) <|
  .act recordRoot <|
  .act (.pushRoot (tree (by decide)) (read "id")) <|
  .result (read "id")

/-- Full own_path_root. -/
def root : Function rootArgs :=
  ⟨"own_path_root",
    .hit (.two .lookup (read "tree") (read "root")) (read "value") <|
    .bind "raw" .infer (.one .narrow (.one .count (.one .paths (read "tree")))) <|
    .bind "id" .explicit (.one .ordinal (.one .wide (read "raw"))) installRoot⟩

/-- The one-plus-ordinal capacity calculation has to fit u64. -/
def Sized : Root → Prop
  | .local i | .temp i => i + 1 < 2^64
  | .arena _ => True

private theorem within (xs : List UInt32) (i : Nat) :
    i < (growTo xs (i + 1) missing).length := by
  change i < (grow xs (i+1)).length
  rw [grow_length]
  omega

/-- Separate proof of the root match, including both indexed assignments. -/
theorem record_exact (lookup : Lookup) (s : State) (v : UInt32) (j : Id) {r : Root}
    (size : Sized r) :
    recordRoot.run lookup (j, v, s, r, ()) =
      some (j, v, {s with slots := s.slots.set (base r) v}, r, ()) := by
  cases r <;> simp only [Sized] at size <;>
    simp [recordRoot, Effect.run, Prove.Source.Typed.Term.eval, unary, binary, literal, meaning,
      tree, read, resolve, Ref.get, Ref.set, size, base, Column.get, Column.put,
      guard, within, Slots.set] <;> rfl

theorem install_root (lookup : Lookup) (s : State) {r : Root} (size : Sized r) :
    installRoot.run lookup (s.freshId, s.raw, s, r, ()) =
      some ((s.freshId, s.raw, s.addRoot r, r, ()), s.freshId) := by
  simp [installRoot, Body.run, Effect.run, Record.eval, rootRecord,
    Prove.Source.Typed.Term.eval, literal, meaning,
    tree, read, resolve, Ref.get, Ref.set, record_exact lookup _ _ _ size]
  rfl

/-- Uniform agreement on both the hit and allocation paths. The return
value is the ordinal constructed by the actual narrowing and widening. -/
theorem root_exact {lookup : Lookup} (library : ∀ s r, lookup s r = some (s.rootOpt r))
    (s : State) {r : Root} (size : Sized r) :
    root.run lookup s (r, ()) = some (s.root r) := by
  have installed := install_root lookup s size
  simp only [State.freshId, State.raw] at installed
  cases hit : s.rootOpt r with
  | some id =>
    simp [Function.run, root, Body.run, Prove.Source.Typed.Term.eval, binary, meaning,
      library, hit, read, resolve, Ref.get, State.root]
  | none =>
    simp [Function.run, root, Body.run, Prove.Source.Typed.Term.eval, unary, binary, meaning,
      library, hit, read, resolve, Ref.get, -UInt32.toNat_ofNat', -Nat.reducePow, installed, State.root]
    rfl

end Blood.Compiler.Own.Raw.Source
