import Blood.Compiler.Infer.Intern.Source.Language

namespace Blood.Compiler.Infer.Intern.Source
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)
open Prove.Source.Typed.Control (Actions Runtime Output)

/-- The grow loop fills a local vector. All other writes to buckets
through the index act on the public receiver's field. -/
inductive Target (Γ : Scope) where
  /-- A mutable local or formal parameter. -/
  | vector (d : Ref "buckets" Kind.buckets Γ)
  /-- Field of the caller's mutable interner. -/
  | field (d : Ref "ix" Kind.ix Γ)

section
variable {Γ : Scope}

/-- Physical receiver in an argument or assignment. -/
def Target.erase : Target Γ → Surface.Expr
  | .vector _ => .var "buckets"
  | .field _ => .field (.var "ix") "buckets"

/-- Read the current contents. -/
def Target.get (env : Environment Value Γ) : Target Γ → Buckets
  | .vector d => d.get env
  | .field d => (d.get env).buckets

/-- Replace the vector at its original mutable location. -/
def Target.set (env : Environment Value Γ) (bs : Buckets) : Target Γ → Environment Value Γ
  | .vector d => d.set bs env
  | .field d => d.set { d.get env with buckets := bs } env

end

/-- A mutable reference to the interner. -/
abbrev Receiver (Γ : Scope) := Ref "ix" Kind.ix Γ

/-- Direct edits, calls with mutable arguments and the mutating
predicate used by the borrowed entry point. -/
inductive Effect : Scope → Option Kind → Type where
  /-- Bucket insertion. -/
  | set {Γ} (d : Target Γ) (slot : Term Γ .size) (x : Term Γ .maybe) : Effect Γ none
  /-- Clearing the cache. -/
  | hashes {Γ} (d : Receiver Γ) (v : Term Γ .hashes) : Effect Γ none
  /-- Installing a replacement bucket vector. -/
  | buckets {Γ} (d : Receiver Γ) (v : Term Γ .buckets) : Effect Γ none
  /-- Resetting or advancing the prefix counter. -/
  | indexed {Γ} (d : Receiver Γ) (n : Term Γ .size) : Effect Γ none
  /-- Append the next hash. -/
  | pushHash {Γ} (d : Receiver Γ) (h : Term Γ .hash) : Effect Γ none
  /-- Append a new node to the caller-owned type table. -/
  | pushNode {Γ} (d : Ref "table" Kind.types Γ) (row : Term Γ .node) : Effect Γ none
  /-- Placement into either kind of vector. -/
  | place {Γ} (ns : Term Γ .nodes) (hs : Term Γ .hashes) (d : Target Γ)
      (idx : Term Γ .size) : Effect Γ none
  /-- Rebuild the receiver's index. -/
  | grow {Γ} (ns : Term Γ .nodes) (d : Receiver Γ) (n : Term Γ .size) : Effect Γ none
  /-- The negated guard is true in linear mode. -/
  | scan {Γ} (ns : Term Γ .nodes) (d : Receiver Γ) : Effect Γ (some .bool)
  /-- Publish a hashed miss. -/
  | record {Γ} (ns : Term Γ .nodes) (d : Receiver Γ) (h : Term Γ .hash)
      (slot idx : Term Γ .size) : Effect Γ none

private def column (name : String) : Surface.Expr := .field (.var "ix") name

private def push (v x : Surface.Expr) : Surface.Expr :=
  .call (.field v "push") (.cons x .nil)

private def invoke (name : String) (ns : Surface.Expr) (tail : Surface.Args) : Surface.Expr :=
  .call (.var name) (.cons ns (.cons (.byMut (.var "ix")) tail))

/-- Preserve all receiver names, argument types and modes. -/
abbrev actions : Actions language where
  Element := fun _ _ => Empty
  Optional := fun _ _ => Empty
  Op := Effect
  erase := fun
    | .set d i v => .store (.index d.erase i.erase) v.erase
    | .hashes _ v => .store (column "hashes") v.erase
    | .buckets _ v => .store (column "buckets") v.erase
    | .indexed _ v => .store (column "indexed") v.erase
    | .pushHash _ h => push (column "hashes") h.erase
    | .pushNode _ row => push (.field (.var "table") "nodes") row.erase
    | .place ns hs d i => .call (.var "ty_ix_place")
        (.cons ns.erase (.cons hs.erase (.cons (.byMut d.erase) (.cons i.erase .nil))))
    | .grow ns _ n => invoke "ty_ix_grow" ns.erase (.cons n.erase .nil)
    | .scan ns _ => .unary .not (invoke "ty_ix_sync" ns.erase .nil)
    | .record ns _ h slot idx => invoke "ty_ix_record_hashed" ns.erase
        (.cons h.erase (.cons slot.erase (.cons idx.erase .nil)))

/-- A write outside the physical vector fails execution. -/
def put (bs : Buckets) (i : Nat) (v : Option TypeId) : Option Buckets :=
  if i < bs.length then some (bs.set i v) else none

/-- Effects update exactly their resolved target. -/
def act (lib : Library) : {Γ : Scope} → {k : Option Kind} → Effect Γ k → Environment Value Γ →
    Option (Output Value k × Environment Value Γ)
  | _, _, .set d i x, env => do
    let bs ← put (d.get env) (← i.eval (meaning lib) env) (← x.eval (meaning lib) env)
    return ((), d.set env bs)
  | _, _, .hashes d v, env => do
    return ((), d.set { d.get env with hashes := ← v.eval (meaning lib) env } env)
  | _, _, .buckets d v, env => do
    return ((), d.set { d.get env with buckets := ← v.eval (meaning lib) env } env)
  | _, _, .indexed d n, env => do
    return ((), d.set { d.get env with indexed := ← n.eval (meaning lib) env } env)
  | _, _, .pushHash d h, env => do
    return ((), d.set { d.get env with hashes := (d.get env).hashes ++ [← h.eval (meaning lib) env] } env)
  | _, _, .pushNode d row, env => do
    return ((), d.set (d.get env ++ [← row.eval (meaning lib) env]) env)
  | _, _, .place ns hs d i, env => do
    let bs ← lib.place ⟨← ns.eval (meaning lib) env, ← hs.eval (meaning lib) env, d.get env⟩
      ⟨← i.eval (meaning lib) env⟩
    return ((), d.set env bs)
  | _, _, .grow ns d n, env => do
    let ix ← lib.grow (← ns.eval (meaning lib) env) (d.get env) (← n.eval (meaning lib) env)
    return ((), d.set ix env)
  | _, _, .scan ns d, env => do
    let (mode, ix) ← lib.sync (← ns.eval (meaning lib) env) (d.get env)
    return (decide (mode = .scan), d.set ix env)
  | _, _, .record ns d h slot idx, env => do
    let ix ← lib.record (← ns.eval (meaning lib) env) (d.get env) (← h.eval (meaning lib) env)
      (← slot.eval (meaning lib) env) (← idx.eval (meaning lib) env)
    return ((), d.set ix env)

/-- Pure and effectful calls share the linked library. -/
abbrev runtime (lib : Library) : Runtime actions where
  toMeaning := meaning lib
  items := Empty.elim
  payload := Empty.elim
  act := act lib

end Blood.Compiler.Infer.Intern.Source
