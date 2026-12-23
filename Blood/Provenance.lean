import Blood.Memory

/-! Return-only functions borrow from parameters or their own frame.
Actual arguments can point at arbitrary projections, including the same place. -/
namespace Blood

/-- A projection from a root in a particular naming context. -/
structure Place (α : Type) where
  /-- The storage being projected. -/
  root : α
  /-- Outermost field first. -/
  path : Path
deriving DecidableEq

/-- An exported origin can only name a formal parameter. -/
abbrev Origin (k : Nat) := Place (Fin k)

/-- Function bodies also have access to a record of frame-local bindings. -/
inductive Root (k : Nat) where
  /-- An incoming borrow. -/
  | param (index : Fin k)
  /-- The record belonging to this invocation. -/
  | frame
deriving DecidableEq

/-- A possible borrow inside a body, before the escape check. -/
abbrev Source (k : Nat) := Place (Root k)

/-- Pure functions with a common number of inputs and one returned view. -/
inductive ViewExpr (n k : Nat) where
  /-- Borrow a place directly. -/
  | borrow (source : Source k)
  /-- Either branch may produce the result. -/
  | choice (left right : ViewExpr n k)
  /-- Forward a result, substituting actual places for the callee's parameters. -/
  | call (callee : Fin n) (args : Fin k → Source k)

/-- A closed collection of view-returning functions. -/
abbrev Views (n k : Nat) := Fin n → ViewExpr n k

/-- Candidate origin sets. Recursive calls need no special trust. -/
abbrev Origins (n k : Nat) := Fin n → List (Origin k)

variable {n k : Nat}

/-- Substitute actual arguments at the call site, preserving field order. -/
def Origin.instantiate {α : Type} (args : Fin k → Place α) (o : Origin k) : Place α :=
  let base := args o.root
  ⟨base.root, base.path ++ o.path⟩

/-- Re-express a caller-visible claim in the body's namespace. -/
def Origin.source (o : Origin k) : Source k := ⟨.param o.root, o.path⟩

/-- Compute possible return sources without unfolding calls. -/
def sources (s : Origins n k) : ViewExpr n k → List (Source k)
  | .borrow src => [src]
  | .choice a b => sources s a ++ sources s b
  | .call f args => (s f).map (Origin.instantiate args)

/-- Check all bodies, including both branches. No exported claim can cover a local. -/
def validateOrigins (p : Views n k) (s : Origins n k) : Bool :=
  (List.finRange n).all fun f =>
    (sources s (p f)).all fun src => decide (src ∈ (s f).map Origin.source)

/-- Caller-relative paths protected by a particular call. -/
def lenders (origins : List (Origin k)) (args : Fin k → Path) : List Path :=
  origins.map fun o => args o.root ++ o.path

/-- Runtime storage identity. Recursive invocations have distinct frames. -/
inductive Owner where
  /-- The record surviving the entire call. -/
  | caller
  /-- Locals at a given depth of the call stack. -/
  | frame (depth : Nat)

/-- Runtime addresses keep the identity of the original lender. -/
abbrev Address := Place Owner

/-- The root call starts with borrows into the caller's record. -/
def incoming (args : Fin k → Path) (i : Fin k) : Address := ⟨.caller, args i⟩

/-- Resolve a place without using any proposed origin sets. -/
def resolve (depth : Nat) (env : Fin k → Address) (src : Source k) : Address :=
  match src.root with
  | .param i => ⟨(env i).root, (env i).path ++ src.path⟩
  | .frame => ⟨.frame depth, src.path⟩

/-- Execution can return even a local address. Checking must rule that out.
The memory snapshot includes each frame at borrow time, before it is popped. -/
inductive Returns (p : Views n k) (mem : Owner → Value) :
    Nat → (Fin k → Address) → ViewExpr n k → Address → Value → Prop where
  /-- Observe the value at borrow time. -/
  | borrow {d env src v} :
      (mem (resolve d env src).root).read (resolve d env src).path = some v →
      Returns p mem d env (.borrow src) (resolve d env src) v
  /-- Return the result of the first alternative. -/
  | left {d env a b addr v} :
      Returns p mem d env a addr v → Returns p mem d env (.choice a b) addr v
  /-- Return the result of the second alternative. -/
  | right {d env a b addr v} :
      Returns p mem d env b addr v → Returns p mem d env (.choice a b) addr v
  /-- Enter a fresh frame, then forward the callee's actual address and value. -/
  | call {d env f args addr v} :
      Returns p mem (d + 1) (resolve d env ∘ args) (p f) addr v →
      Returns p mem d env (.call f args) addr v

variable {p : Views n k} {s : Origins n k} {mem : Owner → Value}
  {d : Nat} {env : Fin k → Address} {addr : Address} {v : Value}

private theorem checked_source (ok : validateOrigins p s = true) (f : Fin n)
    {src : Source k} (listed : src ∈ sources s (p f)) :
    ∃ o ∈ s f, o.source = src := by
  simp only [validateOrigins, List.all_eq_true, decide_eq_true_eq] at ok
  exact List.mem_map.mp (ok f (List.mem_finRange f) src listed)

-- Substituting a forwarded borrow statically agrees with entering a new
-- frame dynamically, even when the caller passes one of its own locals.
private theorem resolve_call (depth : Nat) (args : Fin k → Source k) (o : Origin k) :
    resolve depth env (o.instantiate args) =
      resolve (depth + 1) (resolve depth env ∘ args) o.source := by
  cases h : (args o.root).root <;>
    simp [Origin.instantiate, Origin.source, resolve, h, List.append_assoc]

private theorem sources_sound (ok : validateOrigins p s = true) {e : ViewExpr n k}
    (run : Returns p mem d env e addr v) :
    ∃ src ∈ sources s e, resolve d env src = addr := by
  induction run with
  | borrow => exact ⟨_, List.mem_singleton_self _, rfl⟩
  | left _ ih =>
    obtain ⟨src, listed, found⟩ := ih
    exact ⟨src, List.mem_append_left _ listed, found⟩
  | right _ ih =>
    obtain ⟨src, listed, found⟩ := ih
    exact ⟨src, List.mem_append_right _ listed, found⟩
  | @call d env f args addr v _ ih =>
    obtain ⟨src, listed, found⟩ := ih
    obtain ⟨o, claimed, rfl⟩ := checked_source ok f listed
    exact ⟨o.instantiate args, List.mem_map.mpr ⟨o, claimed, rfl⟩,
      (resolve_call d args o).trans found⟩

/-- Every terminating call returns a projection of a declared argument.
The statement holds even for inputs borrowed from an enclosing frame. -/
theorem origin_sound (ok : validateOrigins p s = true) {f : Fin n}
    (run : Returns p mem d env (p f) addr v) :
    ∃ o ∈ s f, o.instantiate env = addr := by
  obtain ⟨src, listed, found⟩ := sources_sound ok run
  obtain ⟨o, claimed, rfl⟩ := checked_source ok f listed
  exact ⟨o, claimed, found⟩

private theorem Returns.read {e : ViewExpr n k} (run : Returns p mem d env e addr v) :
    (mem addr.root).read addr.path = some v := by
  induction run with
  | borrow found => exact found
  | left _ ih | right _ ih | call _ ih => exact ih

/-- On return to the outer caller, popping all callee frames leaves the
result address readable and the original borrowed value intact. -/
theorem no_frame_escape (ok : validateOrigins p s = true) {f : Fin n} {args : Fin k → Path}
    (run : Returns p mem 0 (incoming args) (p f) addr v) :
    addr.root = .caller ∧ addr.path ∈ lenders (s f) args ∧
      (mem .caller).read addr.path = some v := by
  obtain ⟨o, claimed, rfl⟩ := origin_sound ok run
  exact ⟨rfl, List.mem_map.mpr ⟨o, claimed, rfl⟩, run.read⟩

end Blood
