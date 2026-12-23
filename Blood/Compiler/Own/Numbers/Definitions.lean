import Blood.Compiler.Own.Numbers.Expression

namespace Blood.Compiler.Own.Numbers

namespace Context
variable (g : Context)

/-- Any addressable part of a register. -/
def register (p : Nat) : Option Reg := do
  let b ← g.places[p]?
  match b.place.root with
  | .local i => some (.local i)
  | .temp i => some (.temp i)
  | .arena _ => none

/-- A source transfer may be treated as an integer copy only for
corresponding whole places with an identical primitive format. -/
def copy (r dst : Reg) : Source :=
  match g.format r, g.format dst with
  | some a, some b => if a = b then .copy r else .unknown
  | _, _ => .unknown

/-- An untracked update may overwrite any prior relation at its root. -/
def clobber (p : Nat) : Option Write :=
  (g.register p).map fun r => ⟨r, .unknown⟩

/-- A projected integer operation either has a precise interpretation
or writes an unconstrained result. No name table is consulted. -/
def definition : Op → Option Write
  | .read dst p =>
    let v := Reg.temp dst
    some ⟨v, match g.whole p with
      | some r => g.copy r v
      | none => .unknown⟩
  | .fill p src _ =>
    match g.whole p with
    | some dst => some ⟨dst, g.copy (.temp src) dst⟩
    | none => g.clobber p
  | .literal dst n =>
    let v := Reg.temp dst
    some ⟨v, match g.format v with
      | some f => .literal n f
      | none => .unknown⟩
  | .cast dst src =>
    let v := Reg.temp dst
    some ⟨v, match g.format (.temp src), g.format v with
      | some _, some f => .cast f (.temp src)
      | _, _ => .unknown⟩
  | .unknown dst => some ⟨.temp dst, .unknown⟩
  | .bind i => some ⟨.local i, .unknown⟩
  | .skip => none

/-- Initialize a formal, retaining its original position in the call. -/
def parameter (i : Nat) : Write :=
  ⟨.local i, match g.format (.local i) with
    | some f => .param i f
    | none => .unknown⟩

/-- All possible writers in the projection. A mutable use can change its
root even when there is no explicit assignment to that root. -/
def definitions : List Write :=
  (List.range g.input.params).map g.parameter ++
  g.input.mutations.filterMap g.clobber ++
  g.input.phis.map (fun i => ⟨.temp i, .unknown⟩) ++
  g.input.ops.filterMap g.definition

end Context

namespace Write

/-- One concrete register write. -/
def put (s : Registers) (r : Reg) (value : Int) : Registers :=
  fun k => if k = r then some value else s k

/-- Any sequence of the projected writes, with arbitrary choices for
untracked results. This includes any valid block order, repeated execution
of the same operation, and interleavings of unrelated writes. -/
inductive Reachable (ops : List Write) (args : Inputs) : Registers → Prop where
  /-- No register is defined yet. -/
  | empty : Reachable ops args (fun _ => none)
  /-- Only initialized operands can be read. -/
  | assign {s : Registers} {w : Write} {x value : Int} (prior : Reachable ops args s)
      (mem : w ∈ ops) (computed : w.source.read args s x = some value) :
      Reachable ops args (put s w.dst value)

/-- Validate the proposed expression for every possible writer, even
those executed after the first observation of this register. -/
def accepts (syms : Symbols) (w : Write) : Bool :=
  match syms.lookup w.dst with
  | none => true
  | some x => w.source.symbolic syms == some x

theorem accepts_iff {syms : Symbols} {w : Write} :
    accepts syms w = true ↔
      ∀ e, syms.lookup w.dst = some e → w.source.symbolic syms = some e := by
  unfold accepts
  cases syms.lookup w.dst <;> simp

theorem invariant {syms : Symbols} {ops : List Write} {args : Inputs} {s : Registers}
    (cert : ops.all (accepts syms) = true) (run : Reachable ops args s) : Agrees args syms s := by
  induction run with
  | empty => exact fun _ _ _ _ h => by contradiction
  | @assign before w x value _ mem computed ih =>
    intro r e v known live
    unfold put at live
    split at live
    · rename_i eq
      subst r
      cases live
      exact Source.sound ih (accepts_iff.mp (List.all_eq_true.mp cert w mem) _ known) computed
    · exact ih r e v known live

/-- A simple producer for the certificate. Give up on multiply defined
registers. The proof above does not depend on this choice or on the scan order. -/
def infer (ops : List Write) : Symbols :=
  ops.foldl (fun prior w =>
    if ops.countP (fun other => other.dst == w.dst) = 1 then
      match w.source.symbolic prior with
      | none => prior
      | some e => (w.dst, e) :: prior
    else prior) []

end Write
end Blood.Compiler.Own.Numbers
