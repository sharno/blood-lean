import Blood.Compiler.Types.Program.Helpers
import Blood.Compiler.Types.Format

namespace Blood.Compiler.Types.Program

/-- The cast predicate sees one type table. -/
abbrev castArgs : Scope := [("types", .table), ("src", .tid), ("dst", .tid)]

/-- The integer pair arm with all four field bindings. -/
abbrev ints : Scope :=
  [("sa", .bool), ("ba", .byte), ("sb", .bool), ("bb", .byte),
    ("di", .size), ("si", .size)] ++ castArgs

/-- Same-signed widening and the unsigned-to-signed strict-width case. -/
def allowed : Term ints .bool :=
  let sa : Term ints .bool := read "sa"
  let sb : Term ints .bool := read "sb"
  let fits : Term ints .bool := .two .noWider (read "ba") (read "bb")
  .either (.either
    (.both (.both (.one .neg sa) (.one .neg sb)) fits)
    (.both (.both sa sb) fits))
    (.both (.both (.one .neg sa) sb) (.two .narrower (read "ba") (read "bb")))

/-- The complete `lossless_int_cast_tys` declaration. -/
def cast : Query castArgs .bool :=
  ⟨.pub, "lossless_int_cast_tys",
    .bind "si" .infer (.one .index (read "src")) <|
    .bind "di" .infer (.one .index (read "dst")) <|
    .early (.either (beyond (read "types") (read "si"))
      (beyond (read "types") (read "di"))) (.lit (.bool false)) <|
    .value <| .casesOf (.two .pair (row (read "types") (read "si"))
      (row (read "types") (read "di"))) <|
    .cons (.pair (.int "sa" "ba") (.int "sb" "bb")) allowed <|
    .cons .any (.lit (.bool false)) .nil⟩

/-- Fail the comparison on absent rows and every non-integer node. -/
def widening : Option Ty → Option Ty → Bool
  | some (.int s m), some (.int t n) => Format.widening ⟨s, m⟩ ⟨t, n⟩
  | some _, _ | none, _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem compare_rows (lib : Imports) (table : List Ty) (x y : Nat) (p q : Ty) :
    (Prove.Source.Typed.Choices.eval (L := language) (Γ :=
      ("di", Kind.size) :: ("si", Kind.size) :: castArgs)
      (k := Kind.pair) (t := Kind.bool) (meaning lib)
      (.cons (.pair (.int "sa" "ba") (.int "sb" "bb")) allowed
        (.cons .any (.lit (.bool false)) .nil)) (p, q) (y, x, table, x, y, ())) =
      some (widening (some p) (some q)) := by
  cases p <;> try rfl
  cases q <;> try rfl
  case int.int s m t n =>
    cases s <;> cases t <;> try rfl
    all_goals
      by_cases fits : m ≤ n <;>
        simp [Prove.Source.Typed.Choices.eval, Prove.Source.Typed.Term.eval, allowed,
          Prove.Source.Typed.prepend, read, ref, Prove.Source.resolve, Prove.Source.Ref.get,
          meaning, unary, binary, select, Node.select, fits, widening, Format.widening]

theorem cast_exact (lib : Imports) (table : List Ty) (x y : Nat) :
    cast.body.run (meaning lib) (table, x, y, ()) =
      some (widening table[x]? table[y]?) := by
  by_cases left : x < table.length
  · by_cases right : y < table.length
    · simp [cast, beyond, nodes, row, Prove.Source.Typed.Block.run,
        Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Prove.Source.Ref.get,
        meaning, unary, binary, left, right, Nat.not_le.mpr left, Nat.not_le.mpr right]
      exact compare_rows lib table x y _ _
    · simp [cast, beyond, nodes, Prove.Source.Typed.Block.run,
        Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Prove.Source.Ref.get,
        meaning, unary, binary, left, Nat.not_le.mpr left, Nat.le_of_not_gt right, literal,
        Prove.Source.Typed.Context.leave, widening]
  · simp [cast, beyond, nodes, Prove.Source.Typed.Block.run,
      Prove.Source.Typed.Term.eval, read, ref, Prove.Source.resolve, Prove.Source.Ref.get,
      meaning, unary, binary, Nat.le_of_not_gt left, literal, Prove.Source.Typed.Context.leave,
      widening]

end Blood.Compiler.Types.Program
