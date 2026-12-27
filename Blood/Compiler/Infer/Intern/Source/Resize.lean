import Blood.Compiler.Infer.Intern.Source.Loops

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed.Control (Stmt Routine Passing)

/-- Exactly the load test shared by growth, sync and publication. -/
def overloaded {Γ : Scope} (n cap : Term Γ .size) : Term Γ .bool :=
  .two .gt (.two .times n (.lit (.num 10))) (.two .times cap (.lit (.num 7)))

/-- The upper capacity bound is also enough for the intermediate
sevenfold product. -/
theorem load {lib : Library} {Γ : Scope} {env : Environment Value Γ} {n cap : Nat}
    {count capacity : Term Γ .size} (left : count.eval (meaning lib) env = some n)
    (right : capacity.eval (meaning lib) env = some cap) (fits : n ≤ 2^32) (limit : cap ≤ 2^33) :
    (overloaded count capacity).eval (meaning lib) env = some (decide (n * 10 > cap * 7)) := by
  have nword : word (n * 10) = some (n * 10) := ite_eq_left (by omega)
  have cword : word (cap * 7) = some (cap * 7) := ite_eq_left (by omega)
  simp only [overloaded, Prove.Source.Typed.Term.eval, left, right, meaning, Option.bind_eq_bind,
    Option.bind_some, nword, cword]

namespace Grow

/-- Rehash the prefix including all duplicates in the input. -/
abbrev args : Scope := [("nodes", .nodes), ("ix", .ix), ("min_entries", .size)]

/-- The capacity before and after doubling. -/
abbrev loop : Scope := ("cap", .size) :: args

/-- The fresh vector is local until rehashing has completed. -/
abbrev locals : Scope := ("buckets", .buckets) :: loop

/-- Original test preceding each doubling. -/
def test : Term loop .bool := overloaded (read "min_entries") (read "cap")

/-- The only mutation within the capacity loop. -/
def double : Code none loop :=
  .assign (ref "cap" .size) (.two .times (read "cap") (.lit (.num 2)))

/-- Reinsert a cached row with its original ID. -/
def insert : Code none (("i", .size) :: locals) :=
  .act (.place (read "nodes") (.one .hashes (read "ix")) (.vector (ref "buckets" .buckets)) (read "i"))

/-- Allocate, replay then install a new bucket vector. -/
def rebuild : Code none loop :=
  .bind "buckets" .explicit (.two .filled (read "cap") (.lit .vacant)) <|
    .seq (.range "i" .infer (.lit (.num 0)) (.one .count (.one .hashes (read "ix"))) insert)
      (.act (.buckets (ref "ix" .ix) (read "buckets")))

/-- Pinned grow declaration. -/
def code : Routine actions args none where
  visibility := .priv
  name := "ty_ix_grow"
  passing := fun n => if n = "ix" then .mutable else .value
  body := .bind "cap" .explicit (.lit (.num 16)) (.seq (.whileLoop test double) rebuild)

end Grow
end Blood.Compiler.Infer.Intern.Source
