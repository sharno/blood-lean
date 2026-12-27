import Blood.Compiler.Infer.Intern.Source.Actions

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Passing)

/-- Typed statements for the type interner. -/
abbrev Code := Stmt actions

/-- Both loops short-circuit on the cached hash before reading the row. -/
def matchesKey {Γ : Scope} (hs : Term Γ .hashes) (ns : Term Γ .nodes)
    (c : Term Γ .size) (h : Term Γ .hash) (row : Term Γ .node) : Term Γ .bool :=
  .both (.two .cached (.two .hash hs c) h) (.two .same (.two .row ns c) row)

/-- Advance to the next slot and continue only after a collision. -/
def advance {Γ : Scope} {result : Option Kind} (d : Ref "slot" Kind.size Γ)
    (m : Term Γ .size) : Code result Γ :=
  .seq (.assign d (.two .mask (.two .plus (.var d) (.lit (.num 1))) m)) .next

namespace Probe

/-- Written order of the two inputs and search key. -/
abbrev args : Scope := [("nodes", .nodes), ("ix", .ix), ("node", .node), ("h", .hash)]

/-- Loop carried state. -/
abbrev locals : Scope := [("slot", .size), ("mask", .size)] ++ args

/-- The widened offset and its original candidate. -/
abbrev occupied : Scope := [("c", .size), ("cand", .word)] ++ locals

/-- The identical hit test used by placement. -/
def test : Term occupied .bool :=
  matchesKey (.one .hashes (read "ix")) (read "nodes") (read "c") (read "h") (read "node")

/-- A match stops before incrementing the offset. -/
def collision : Code (some .answer) occupied :=
  .seq (.whenTrue test (.yieldValue rfl
    (.two .pair (.one .explicit (read "c")) (read "slot"))))
    (advance (ref "slot" .size) (read "mask"))

/-- Both arms of one iteration, including the empty-option result. -/
def body : Code (some .answer) locals :=
  .matchOn (.two .slot (.one .buckets (read "ix")) (read "slot"))
    (.cons .gap (.yieldValue rfl (.two .pair (.lit .absent) (read "slot")))
      (.cons .candidate (.bind "c" .infer (.one .widen (read "cand")) collision) .nil))

/-- Read-only probe returning both the hit and the final bucket. -/
def code : Routine actions args (some .answer) where
  visibility := .priv
  name := "ty_ix_probe"
  body :=
    .bind "mask" .infer (.two .minus (.one .capacity (.one .buckets (read "ix"))) (.lit (.num 1))) <|
    .bind "slot" .infer (.two .home (read "h") (read "mask")) <|
    .loopResult rfl body

end Probe
namespace Place

/-- Placement operates directly on the three vectors. -/
abbrev args : Scope := [("nodes", .nodes), ("hashes", .hashes), ("buckets", .buckets), ("idx", .size)]

/-- The cached key is loaded once before entering the loop. -/
abbrev locals : Scope :=
  [("slot", .size), ("node", .node), ("h", .hash), ("mask", .size)] ++ args

/-- Both widths of an occupied bucket index. -/
abbrev occupied : Scope := [("c", .size), ("cand", .word)] ++ locals

/-- Only the empty case writes the new ID. -/
def write : Code none locals :=
  .act (.set (.vector (ref "buckets" .buckets)) (read "slot")
    (.one .occupied (.one .narrow (read "idx"))))

/-- Compare the hash before indexing the type table. -/
def test : Term occupied .bool :=
  matchesKey (read "hashes") (read "nodes") (read "c") (read "h") (read "node")

/-- A duplicate ends the loop without replacing the first ordinal. -/
def collision : Code none occupied :=
  .seq (.whenTrue test .stop) (advance (ref "slot" .size) (read "mask"))

/-- Exactly one mutation on a miss. -/
def body : Code none locals :=
  .matchOn (.two .slot (read "buckets") (read "slot"))
    (.cons .gap (.seq write .stop)
      (.cons .candidate (.bind "c" .infer (.one .widen (read "cand")) collision) .nil))

/-- The same wraparound as the probe, with a mutable bucket vector. -/
def code : Routine actions args none where
  visibility := .priv
  name := "ty_ix_place"
  passing := fun n => if n = "buckets" then .mutable else .value
  body :=
    .bind "mask" .infer (.two .minus (.one .capacity (read "buckets")) (.lit (.num 1))) <|
    .bind "h" .infer (.two .hash (read "hashes") (read "idx")) <|
    .bind "node" .infer (.two .row (read "nodes") (read "idx")) <|
    .bind "slot" .infer (.two .home (read "h") (read "mask")) <|
    .forever body

end Place
end Blood.Compiler.Infer.Intern.Source
