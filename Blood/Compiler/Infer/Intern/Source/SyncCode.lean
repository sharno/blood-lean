import Blood.Compiler.Infer.Intern.Source.Resize

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Passing)

/-- The physical bucket count is always read from the current receiver. -/
def bucketCount {Γ : Scope} (ix : Term Γ .ix) : Term Γ .size := .one .capacity (.one .buckets ix)

namespace Sync

/-- Synchronizing returns a mode bit and a modified interner. -/
abbrev args : Scope := [("nodes", .nodes), ("ix", .ix)]

/-- Save the input length before any replacement. -/
abbrev locals : Scope := ("n", .size) :: args

/-- The inner iterator shadows no other names. -/
abbrev iteration : Scope := ("i", .size) :: locals

/-- Shrinking below the old indexed prefix clears all metadata together. -/
def reset : Code (some .bool) locals :=
  .whenTrue (.two .gt (.one .indexed (read "ix")) (read "n")) <|
    .seq (.act (.hashes (ref "ix" .ix) (.lit .hashes))) <|
    .seq (.act (.buckets (ref "ix" .ix) (.lit .buckets))) <|
    .act (.indexed (ref "ix" .ix) (.lit (.num 0)))

/-- An empty bucket vector can enter either mode. -/
def vacant : Term locals .bool := .two .eq (bucketCount (read "ix")) (.lit (.num 0))

/-- The load test executes only if buckets already exist. -/
def need : Term locals .bool := .either vacant (overloaded (read "n") (bucketCount (read "ix")))

/-- Grow only after the early exits have both been excluded. -/
def reserve : Code (some .bool) locals :=
  .whenTrue need (.act (.grow (read "nodes") (ref "ix" .ix) (read "n")))

/-- A hash becomes readable just before its row is placed. -/
def insert : Code (some .bool) iteration :=
  .seq (.act (.pushHash (ref "ix" .ix) (.one .hash (.two .row (read "nodes") (read "i")))))
    (.act (.place (read "nodes") (.one .hashes (read "ix")) (.field (ref "ix" .ix)) (read "i")))

/-- Publish the processed count once the entire suffix is indexed. -/
def extend : Code (some .bool) locals :=
  .seq (.range "i" .infer (.one .indexed (read "ix")) (read "n") insert) <|
    .seq (.act (.indexed (ref "ix" .ix) (read "n"))) (.result rfl (.lit (.bool true)))

/-- Test the linear cutoff before the synchronized fast path. -/
def chooseMode : Code (some .bool) locals :=
  .early rfl (.both vacant (.two .lt (read "n") (.lit .limit))) (.lit (.bool false)) <|
    .early rfl (.two .eq (.one .indexed (read "ix")) (read "n")) (.lit (.bool true)) <|
    .seq reserve extend

/-- Complete synchronization, including the initial shrink check. -/
def code : Routine actions args (some .bool) where
  visibility := .priv
  name := "ty_ix_sync"
  passing := fun n => if n = "ix" then .mutable else .value
  body := .bind "n" .infer (.one .length (read "nodes")) (.seq reset chooseMode)

end Sync
end Blood.Compiler.Infer.Intern.Source
