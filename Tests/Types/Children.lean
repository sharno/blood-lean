import Tests.Types.ChildSource
import Blood.Compiler.Types.Program.ChildExact
import Blood.Compiler.Types.Program.Collect
import Blood.Compiler.Types.Program.Rebuild

namespace Blood.Compiler.Types.Tests
open Surface.Tests
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Routine)
open Program (meaning empty)

/-- Every element lookup executes the parsed declaration. -/
def access : Program.Imports := { empty with
  child := fun n i =>
    Program.child.checked (excerpt rawchildren 17 29) (meaning empty) (n, i, ()) }

theorem access_exact (n : Ty) (i : Nat) : access.child n i = some n.children[i]? := by
  dsimp only [access]
  rw [Function.checked_eq (fn := Program.child) child_source]
  exact Program.child_exact ..

/-- The number of children bounds the number of pushes. -/
def collect : Program.Imports := { access with
  children := fun n =>
    Program.children.checked (excerpt rawchildren 32 38)
      (Program.runtime access) n.children.length (n, ()) }

theorem collect_exact (n : Ty) : collect.children n = some n.children := by
  dsimp only [collect]
  rw [Routine.checked_eq children_source]
  exact Program.children_exact access_exact n (Nat.le_refl _)

/-- The source uses the same enumeration for every stored child. -/
theorem stored_exact (n : Ty) :
    Program.stored.checked (excerpt rawchildren 61 67) (meaning collect) (n, ()) =
      some n.stored := by
  rw [Function.checked_eq (fn := Program.stored) stored_source]
  exact Program.stored_exact collect_exact n

/-- Run `ty_with_children` directly. Its caller owes the arity condition. -/
def rebuild (n : Ty) (xs : List Nat) : Option Ty :=
  Program.replace.checked (excerpt rawchildren 42 56) (meaning empty) (n, xs, ())

theorem rebuild_exact (n : Ty) {xs : List Nat} (len : xs.length = n.children.length) :
    rebuild n xs = n.withChildren xs := by
  rw [rebuild, Function.checked_eq (fn := Program.replace) replace_source]
  exact Program.replace_exact _ n len

theorem rebuild_iff (n m : Ty) {xs : List Nat} (len : xs.length = n.children.length) :
    rebuild n xs = some m ↔ m.layer.label id = n.layer.label id ∧ m.children = xs := by
  rw [rebuild_exact n len, Ty.withChildren_iff, and_iff_right len]

/-- Combining the two upstream declarations implements a renaming of
every edge, with sharing or identification of IDs allowed. -/
def rename (f : Nat → Nat) (n : Ty) : Option Ty := do
  let kids ← collect.children n
  rebuild n (kids.map f)

theorem rename_exact (f : Nat → Nat) (n : Ty) : rename f n = some (n.remap f) := by
  rw [rename, collect_exact]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [rebuild_exact n (List.length_map f), Ty.withChildren_remap]

/-- Round-trip through the interpreted enumeration and reconstruction. -/
theorem round_trip (n : Ty) : (collect.children n).bind (rebuild n) = some n := by
  rw [collect_exact, Option.bind_some, rebuild_iff n n rfl]
  exact ⟨rfl, rfl⟩

end Blood.Compiler.Types.Tests
