import Blood.Compiler.BIR.Wire.Rows

namespace Blood.Compiler.BIR.Wire
open Codec

/-- The path relative to a loan is separate from the executable place. -/
def Access.location : Access → Place
  | .root p | .through p _ _ => p

/-- Moves and drops may only extract direct structural fields. -/
def Projection.structural : Projection → Bool
  | .field .. | .variant .. | .unionField .. => true
  | .index .. | .deref .. => false

/-- Physical instruction described by a solved ownership action.
The reader keeps the two fields separately and checks their agreement.
Loan transitions live in the parallel effect table. Edit pairs and
reuse tokens are outside the solved instruction fragment. -/
def Effect.witness : Effect → Option Operation
  | .copy d a | .read d a _ => some (.load d a.location)
  | .take d (.root p) =>
    if p.steps.all Projection.structural then
      some (if p.steps.isEmpty then .take d p.root else .load d p)
    else none
  | .take _ (.through ..) => none
  | .copyReg _ (.consume _) => none
  | .copyReg d (.inspect r) | .copyReg d (.acquire r) => some (.copy d r)
  | .fill _ (.inspect _) | .replace _ (.inspect _) => none
  | .fill a (.consume r) | .fill a (.acquire r)
  | .replace a (.consume r) | .replace a (.acquire r) => some (.store a.location r)
  | .drop (.root p) guard none =>
    if p.steps.all Projection.structural && (guard.isNone || p.steps.isEmpty) then
      some (.drop p.root)
    else none
  | .drop (.through ..) _ _ | .drop (.root _) _ (some _) => none
  | .dropValue (.consume _) => some .contractEnd
  | .dropValue (.inspect _) | .dropValue (.acquire _) => none
  | .lend .. | .lendValue .. | .finish .. | .scopeEnd .. | .beginEdit .. | .commitEdit .. => none

/-- Loads, takes, drops and copies need an explicit witness even for
plain register types. Stores may target untracked temporaries. -/
def Operation.bare : Operation → Bool
  | .load .. | .take .. | .drop .. | .copy .. => false
  | .const .. | .binary .. | .contractEnd | .unwindBegin .. | .unwindEnd ..
  | .make .. | .store .. | .checkBounds .. | .strConst .. | .strLen ..
  | .strSlice .. | .sliceLen .. | .call .. => true

namespace Layout.Tables

/-- Check the type and any dynamic index of each projection. -/
def step (t : Tables) : Projection → Bool
  | .index r ty _ => t.ty ty && t.reg r
  | .field _ ty | .variant _ _ ty | .deref ty _ | .unionField _ ty => t.ty ty

/-- Addressable storage in the current function. -/
def location (t : Tables) (p : Place) := t.localSlot p.root && p.steps.all t.step

/-- Access through a loan may use an indexed base, but its relative
path must contain no dynamic indices. -/
def memory (t : Tables) : Access → Bool
  | .root p => t.location p
  | .through p n path => t.location p && t.loan n && path.all fun proj =>
    match proj with
    | .index .. => false
    | .variant .. | .field .. | .unionField .. | .deref .. => t.step proj

/-- Side tables contain only loan lifetime events. -/
def event (t : Tables) : Effect → Bool
  | .lend n a _ parent => t.loan n && t.memory a && parent.all t.loan
  | .lendValue n src parent => t.loan n && t.reg src && parent.all t.loan
  | .finish n => t.loan n
  | .read .. | .take .. | .copy .. | .copyReg .. | .fill .. | .replace ..
  | .drop .. | .dropValue .. | .scopeEnd .. | .beginEdit .. | .commitEdit .. => false

/-- Only owned registers can be consumed. -/
def input (t : Tables) : Use → Bool
  | .consume r => t.reg r && t.func.frames.regs[r.index]? == some .owned
  | .acquire r | .inspect r => t.reg r

/-- In addition to the physical operand, check the loan, transfer mode,
and any guard. The encoded slot must already carry the necessary guard. -/
def action (t : Tables) : Effect → Bool
  | .read d a n => t.reg d && t.memory a && t.loan n &&
      t.func.frames.regs[d.index]? == some (.borrowed n)
  | .take d a | .copy d a => t.reg d && t.memory a
  | .copyReg d src => t.reg d && t.input src &&
      ((src matches .acquire _) == (t.func.frames.regs[d.index]? == some .owned))
  | .fill a src | .replace a src => t.memory a && t.input src
  | .drop a guard none => t.memory a && guard.all fun i =>
      i.val < t.func.frames.flags.length &&
      t.func.code.slots[a.location.root.index]?.any fun s => s.guarded && s.ownership == .lexical
  | .drop _ _ (some _) => false
  | .dropValue src => t.input src
  | .lend .. | .lendValue .. | .finish .. | .scopeEnd .. | .beginEdit .. | .commitEdit .. => false

/-- Both register and address arguments of calls refer to local data. -/
def arg (t : Tables) : Argument → Bool
  | .value r _ => t.reg r
  | .address p _ => t.location p

/-- Check all executable IDs independently of the ghost metadata. -/
def operands (t : Tables) : Operation → Bool
  | .const d _ | .unwindBegin d | .unwindEnd d | .strConst d _ => t.reg d
  | .contractEnd => true
  | .copy d s | .strLen d s => t.reg d && t.reg s
  | .binary d ty _ l r => t.reg d && t.ty ty && t.reg l && t.reg r
  | .make d ref fields => t.reg d && ref.index < t.program.refs.length && fields.all t.reg
  | .load d p | .sliceLen d p | .store p d | .checkBounds p d => t.reg d && t.location p
  | .drop s => t.localSlot s
  | .take d s => t.reg d && t.localSlot s
  | .strSlice d src lo hi _ => [d, src, lo, hi].all t.reg
  | .call d ref args => t.reg d && ref.index < t.program.refs.length && args.all t.arg

/-- An attached action must describe this very instruction. -/
def consistent (t : Tables) (i : Instruction) : Bool :=
  t.operands i.op && match i.ownership with
    | none => i.op.bare
    | some effect => t.action effect && effect.witness == some i.op

theorem agreement {t : Tables} {i : Instruction} {e : Effect}
    (ok : t.consistent i = true) (act : i.ownership = some e) :
    e.witness = some i.op ∧ t.action e = true := by
  simp only [consistent, act, Bool.and_eq_true, beq_iff_eq] at ok
  exact ⟨ok.2.2, ok.2.1⟩

end Layout.Tables
end Blood.Compiler.BIR.Wire
