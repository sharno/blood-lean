import Blood.Compiler.BIR.Wire.Function
import Blood.Compiler.BIR.Wire.Records

namespace Blood.Compiler.BIR.Wire
open Codec

/-- The entry ABI determines the spelling of the optional library plan. -/
inductive ABI where
  /-- Zero-argument executable. -/
  | program
  /-- Reporting entry for plain scalar inputs. -/
  | report
  /-- A library with an empty host ABI plan. -/
  | library
deriving Repr, DecidableEq

/-- The exact entry selector from the envelope. -/
def ABI.tag : ABI → UInt8
  | .program => 0
  | .report => 1
  | .library => 2

/-- The library case has an empty prefix, exports, handles and enums.
All other ABIs must omit this field. -/
def ABI.trailer : ABI → Bytes
  | .program | .report => [0]
  | .library => [1, 0, 0, 0, 0]

/-- The decoded module, retaining the separate definition and frame
tables. Shape and index consistency are checked after decoding. -/
structure Module where
  /-- Target triple as encoded. -/
  target : String
  /-- Reference to the entry function. -/
  entry : Id .reference
  /-- Interned strings. -/
  strings : List String
  /-- References including the symbol identities. -/
  refs : List Reference
  /-- Module types. -/
  types : List Node
  /-- Nominal definitions, with their actual field types. -/
  records : List RecordDef
  /-- Layout order from the separate module table. -/
  order : List (Id .reference)
  /-- Row identities parallel to the frame vector. -/
  definitions : List (Id .reference)
  /-- Solved functions in frame order. -/
  functions : List Function
  /-- Linked names and their reference ordinals. -/
  names : List (Id .reference × String)
deriving Repr, DecidableEq

/-- The compiler's current BIR envelope version. -/
def version : UInt8 := 31

/-- This fragment requires checked bounds, zero arena capacity, no arena
or process state, and empty baked, enum, constant, service and runtime
tables. Each frame is decoded separately and must consume its own slice. -/
private def payload (abi : ABI) : Codec Module :=
  let triple := text.before [abi.tag, 0, 0]
  let entry := (idOf .reference).before [0, 0]
  let types := node.vector.before [0]
  let order := (idOf .reference).vector.before [0, 0, 0, 0]
  let functions := function.framed.vector.before [0]
  let names := (idOf .reference ⊗ text).vector.before (0 :: abi.trailer)
  (triple ⊗ entry ⊗ text.vector ⊗ reference.vector ⊗ types ⊗ recordDef.vector ⊗ order ⊗
    (idOf .reference).vector ⊗ functions ⊗ names).record
      (fun (t, e, s, r, ts, rs, os, ds, fs, ns) => ⟨t, e, s, r, ts, rs, os, ds, fs, ns⟩)
      (fun m => (m.target, m.entry, m.strings, m.refs, m.types, m.records, m.order,
        m.definitions, m.functions, m.names))

/-- The magic and version are fixed bytes, including for slotless functions. -/
def envelope (abi : ABI) : Codec Module :=
  after [66, 73, 82, 1, version] (payload abi)

/-- Hard upper bound of the pinned envelope reader. -/
def maxBytes : Nat := 536870912

/-- Independently parse a complete binary input without asking the
compiler to describe its own bytes. -/
def decode (abi : ABI) (bytes : Bytes) : Option Module :=
  if bytes.length ≤ maxBytes then (envelope abi).decode bytes else none

/-- A successful parse accounts for the complete input, byte for byte. -/
theorem exact_bytes {abi : ABI} {raw : Bytes} {m : Module} (ok : decode abi raw = some m) :
    raw.length ≤ maxBytes ∧ raw = (envelope abi).pack m := by
  unfold decode at ok
  split at ok
  · exact ⟨by assumption, Codec.exact ok⟩
  · contradiction

/-- Every accepted input carries exactly the current version, regardless of its body. -/
theorem current_version {abi : ABI} {raw : Bytes} {m : Module} (ok : decode abi raw = some m) :
    raw[4]? = some version := by
  rw [(exact_bytes ok).2]
  rfl

/-- A stale or future format cannot be accepted even when its payload
would also have parsed under the current grammar. -/
theorem wrong_version {raw : Bytes} {tag : UInt8} (abi : ABI) (read : raw[4]? = some tag)
    (wrong : tag ≠ version) : decode abi raw = none := by
  cases ok : decode abi raw with
  | none => rfl
  | some m => exact absurd (Option.some.inj (read.symm.trans (current_version ok))) wrong

/-- A successful module cannot be reproduced by appending data,
changing a length, or altering any other byte under the same ABI. -/
theorem unique_bytes {abi : ABI} {raw other : Bytes} {m : Module}
    (ok : decode abi raw = some m) (again : decode abi other = some m) :
    raw = other := (exact_bytes ok).2.trans (exact_bytes again).2.symm

variable {abi : ABI} {raw tail : Bytes} {m : Module}

theorem decoded (ok : decode abi raw = some m) : (envelope abi).decode raw = some m := by
  unfold decode at ok
  split at ok <;> first | exact ok | contradiction

/-- The wire reader rejects every nonempty suffix, even if the
altered file would have decoded to a different function. -/
theorem no_extension (ok : decode abi raw = some m) (extra : tail ≠ []) :
    decode abi (raw ++ tail) = none := by
  simp [decode, Codec.no_extension (decoded ok) extra]

/-- No strict prefix can masquerade as a complete module. -/
theorem no_truncation (ok : decode abi (raw ++ tail) = some m) (extra : tail ≠ []) :
    decode abi raw = none := by
  simp [decode, Codec.no_truncation (decoded ok) extra]

end Blood.Compiler.BIR.Wire
