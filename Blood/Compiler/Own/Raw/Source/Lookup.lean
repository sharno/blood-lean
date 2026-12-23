import Blood.Compiler.Own.Raw.Source.Meaning

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Public parameter order of the private helper for root lookup. -/
abbrev lookupArgs : language.Scope := [("tree", .tree), ("root", .root)]

/-- A sparse vector is read only within its current length. -/
def lookupSlot {Γ : language.Scope} (xs : Term Γ .slots) (i : Term Γ .size) : Term Γ .word :=
  .choose (.two .lt i (.one .slotLen xs)) (.two .get xs i) (.lit .missing)

/-- Both indexed arms bind their own i. The arena arm ignores the
block id and reads the single root word. -/
def rawSlot : Term lookupArgs .word :=
  .casesOf (read "root") <|
    .cons .local (.bind "i" .infer (.one .localIndex (read "local"))
      (lookupSlot (.one .locals (read "tree")) (read "i"))) <|
    .cons .temp (.bind "i" .infer (.one .tempIndex (read "temp"))
      (lookupSlot (.one .temps (read "tree")) (read "i"))) <|
    .cons .arena (.one .arena (read "tree")) .nil

/-- Sentinel decoding includes the conversion back into an ordinal. -/
def decodeSlot : Term (("raw", .word) :: lookupArgs) .optional :=
  .choose (.two .equal (read "raw") (.lit .missing)) (.lit .none)
    (.one .someId (.one .ordinal (.one .wide (read "raw"))))

/-- Complete declaration with no imported path helper. -/
def rootOpt : Prove.Source.Typed.Function language lookupArgs .optional :=
  ⟨.priv, "own_path_root_opt", .bind "raw" .infer rawSlot (.value decodeSlot)⟩

private theorem choose_slot (xs : List UInt32) (i : Nat) :
    (if i < xs.length then xs[i]? else some missing) = some (slot xs i) := by
  by_cases h : i < xs.length <;> simp [h, slot]

theorem raw_value (s : State) (r : Root) :
    rawSlot.eval (meaning unavailable) (s, r, ()) = some (s.slots.get (base r)) := by
  cases r <;>
    simp [rawSlot, lookupSlot, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Choices.eval,
      meaning, select, unary, literal, read, resolve, Ref.get,
      binary, Slots.get, base, choose_slot] <;> rfl

theorem decode_value (raw : UInt32) (s : State) (r : Root) :
    decodeSlot.eval (meaning unavailable) (raw, s, r, ()) = some (decode raw) := by
  by_cases eq : raw = missing <;>
    simp [decodeSlot, Prove.Source.Typed.Term.eval, meaning, unary, literal,
      binary, read, resolve, Ref.get, decode, eq, UInt32.toNat_lt_size]

theorem lookup_exact (s : State) (r : Root) :
    rootOpt.body.run (meaning unavailable) (s, r, ()) = some (s.rootOpt r) := by
  rw [rootOpt, Prove.Source.Typed.Block.run, raw_value]
  exact decode_value _ _ _

end Blood.Compiler.Own.Raw.Source
