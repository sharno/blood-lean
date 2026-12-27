import Blood.Compiler.Infer.Intern.Source.Language

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed (Function Block firstIndex)

/-- The IR constructor contains no arguments or explicit fields. -/
def newIndex : Function language [] .ix :=
  ⟨.pub, "TypeInterner.new", .value (.call .empty .nil)⟩

theorem new_eq (lib : Library) : newIndex.body.run (meaning lib) () = some empty := rfl

/-- The linear function reads an arbitrary borrowed key. -/
abbrev linearArgs : Scope := [("nodes", .nodes), ("node", .node)]

/-- Return on the first match, and evaluate the fallback on exhaustion. -/
def find : Function language linearArgs .found :=
  ⟨.priv, "ty_ix_find_linear", .value <| .first "i" (.lit (.num 0)) (.one .length (read "nodes"))
    (.two .same (.two .row (read "nodes") (read "i")) (read "node"))
    (.one .present (read "i")) (.lit .absent)⟩

/-- General offset form, used at the next iteration after a miss. -/
theorem scan {nodes pending : List Ty} {i : Nat} (row : Ty) (suffix : nodes.drop i = pending) :
    firstIndex (fun j => (nodes[j]?).bind fun x => some (decide (x = row))) i pending.length =
      some ((pending.findIdx? (fun x => decide (x = row))).map (i + ·)) := by
  induction pending generalizing i with
  | nil => rfl
  | cons x xs ih =>
    have hit : nodes[i]? = some x := by
      have h := congrArg (fun ys => ys[0]?) suffix
      simpa [List.getElem?_drop] using h
    have tail : nodes.drop (i+1) = xs := by
      exact (List.drop_drop ..).symm.trans (congrArg (List.drop 1) suffix)
    by_cases eq : x = row
    · simp [List.findIdx?_cons, firstIndex, hit, eq]
    · simp [List.findIdx?_cons, firstIndex, hit, eq, ih tail, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem find_eq (lib : Library) (nodes : List Ty) (row : Ty) :
    find.body.run (meaning lib) (nodes, row, ()) = some (linear nodes row) := by
  simp [find, Block.run, Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Ref.get,
    meaning]
  have searched := scan (nodes := nodes) (i := 0) row List.drop_zero
  simp at searched
  erw [searched]
  unfold linear
  cases nodes.findIdx? (fun x => decide (x = row)) <;> rfl

end Blood.Compiler.Infer.Intern.Source
