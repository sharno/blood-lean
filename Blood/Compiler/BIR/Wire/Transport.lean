import Blood.Compiler.BIR.Wire.Varint

/-! The native test harness transports opaque binary modules as lines
of hexadecimal. This reader doesn't call Blood or interpret the format. -/
namespace Blood.Compiler.BIR.Wire

/-- Named module bytes as supplied by the test transport. -/
structure Artifact where
  /-- The requested name, verified separately against the decoded module. -/
  name : String
  /-- Uninterpreted module. -/
  bytes : Bytes
deriving Repr, DecidableEq

private def digit (c : Char) : Option (Fin 16) :=
  if h : 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some ⟨c.toNat - 48, by omega⟩
  else if h : 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some ⟨c.toNat - 87, by omega⟩
  else none

private def pairs : List Char → Bytes → Option Bytes
  | [], acc => some acc.reverse
  | [_], _ => none
  | a :: b :: rest, acc => do
    let hi ← digit a
    let lo ← digit b
    let byte := UInt8.ofNatLT (16 * hi.val + lo.val) (by
      have h := hi.isLt
      have l := lo.isLt
      change 16 * hi.val + lo.val < 256
      omega)
    pairs rest (byte :: acc)

/-- Each byte has two lowercase hexadecimal digits. -/
def fromHex (hex : String) := pairs hex.toList []

/-- Require a nonempty, newline-terminated list of distinct artifacts
with one name and one complete binary payload on each line. -/
def artifacts (input : String) : Option (List Artifact) := do
  let [] :: rev := (input.toList.splitOn '\n').reverse | none
  let rows ← rev.reverse.mapM fun line => do
    let [name, data] := line.splitOn ' ' | none
    if name.isEmpty || data.isEmpty then none else
      return Artifact.mk (String.ofList name) (← pairs data [])
  if rows.isEmpty || !(rows.map Artifact.name).Nodup then none else some rows

end Blood.Compiler.BIR.Wire
