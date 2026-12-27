import Blood.Compiler.BIR.Wire.Varint

/-! A compositional specification of a positional format. Success
identifies the consumed bytes with the encoder of the returned syntax,
even in the middle of another record. No parser is trusted to skip data. -/
namespace Blood.Compiler.BIR.Wire

/-- Suffix independence. The bytes following an accepted value are
not consulted when choosing how to decode it. -/
def Extensible {α : Type} (read : Bytes → Option (α × Bytes)) : Prop :=
  ∀ ⦃src value rest⦄, read src = some (value, rest) →
    ∀ extra, read (src ++ extra) = some (value, rest ++ extra)

/-- The wire format of a supported fragment. A reader may reject
unsupported values. It cannot silently erase or alter any field. -/
structure Codec (α : Type) where
  /-- The canonical spelling of the value, including its discriminants. -/
  pack : α → Bytes
  /-- Read one value and return the remaining input. -/
  read : Bytes → Option (α × Bytes)
  /-- Exactness in any enclosing frame. -/
  exactBytes : ∀ {raw x tail}, read raw = some (x, tail) → raw = pack x ++ tail
  /-- Reading an initial segment is independent of any later fields. -/
  extend : Extensible read

namespace Codec
variable {α β : Type} {raw tail : Bytes} {x : α} {c : Codec α}

/-- At a frame or file boundary, every byte must have been consumed. -/
def decode (fmt : Codec α) (raw : Bytes) : Option α := do
  let (value, []) ← fmt.read raw | none
  return value

theorem exact (ok : c.decode raw = some x) : raw = c.pack x := by
  obtain ⟨⟨val, rest⟩, got, done⟩ := Option.bind_eq_some_iff.mp ok
  cases rest with
  | nil => cases done; simpa using c.exactBytes got
  | cons => contradiction

theorem unique {other : Bytes} (ok : c.decode raw = some x) (same : c.decode other = some x) :
    raw = other := (exact ok).trans (exact same).symm

/-- A constant portion of the format, for magic bytes and fields
restricted to one supported spelling. -/
def literal (expected : Bytes) : Codec Unit where
  pack _ := expected
  read input := if input.take expected.length = expected then some ((), input.drop expected.length)
    else none
  exactBytes := by
    intro input _ _ ok
    split at ok <;> try contradiction
    rename_i yes
    cases ok
    exact (List.take_append_drop expected.length input).symm.trans (by rw [yes])
  extend := by
    intro src _ _ ok extra
    simp only at ok ⊢
    split at ok <;> try contradiction
    rename_i yes
    have room := List.length_take_le' expected.length src
    have fits : expected.length ≤ src.length := by rw [yes] at room; exact room
    cases ok
    rw [List.take_append_of_le_length fits, List.drop_append_of_le_length fits, ite_eq_left yes]

/-- An empty arm, with no payload. -/
def empty : Codec Unit := literal []

/-- The next byte, without integer decoding. -/
def byte : Codec UInt8 where
  pack v := [v]
  read
    | [] => none
    | v :: rest => some (v, rest)
  exactBytes := by
    intro input _ _ ok
    cases input <;> cases ok
    rfl
  extend := by
    intro src _ _ ok extra
    cases src <;> cases ok
    rfl

/-- A bounded unsigned word. The width check is before construction
of the finite value so no narrowing or truncation is possible. -/
def bounded (limit : Nat) : Codec (Fin limit) where
  pack v := Varint.digits 10 v.val
  read input := do
    let (n, rest) ← Varint.read 10 input
    if h : n < limit then some (⟨n, h⟩, rest) else none
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨_, _⟩, hit, rest⟩ := Option.bind_eq_some_iff.mp ok
    simp only at rest
    split at rest <;> try contradiction
    cases rest
    exact (Varint.exact_prefix hit).1
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨n, _⟩, hit, more⟩ := Option.bind_eq_some_iff.mp ok
    simp only at more
    split at more <;> try contradiction
    rename_i inside
    cases more
    simp [Varint.extend hit extra, inside]

theorem bounded_roundtrip {limit : Nat} (n : Fin limit) (fit : limit ≤ 2^64) (rest : Bytes) :
    (bounded limit).read ((bounded limit).pack n ++ rest) = some (n, rest) := by
  have size : n.val < 128 ^ 10 := by omega
  simp [bounded, Varint.roundtrip (by decide : 0 < 10) size, n.isLt]

/-- Pairing is concatenation, in declaration order. -/
def pair (a : Codec α) (b : Codec β) : Codec (α × β) where
  pack p := a.pack p.1 ++ b.pack p.2
  read input := do
    let (v, more) ← a.read input
    let (w, rest) ← b.read more
    return ((v, w), rest)
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨_, _⟩, left, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_, _⟩, right, answer⟩ := Option.bind_eq_some_iff.mp next
    cases answer
    rw [a.exactBytes left, b.exactBytes right, List.append_assoc]
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨_, _⟩, left, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨_, _⟩, right, answer⟩ := Option.bind_eq_some_iff.mp next
    cases answer
    simp [a.extend left extra, b.extend right extra]

/-- Represent a record by the positional product of its fields. -/
def record (a : Codec α) (make : α → β) (fields : β → α)
    (inverse : ∀ v, fields (make v) = v := by intro; rfl) : Codec β where
  pack value := a.pack (fields value)
  read input := (a.read input).map fun (v, rest) => (make v, rest)
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨_, _⟩, read, answer⟩ := Option.map_eq_some_iff.mp ok
    cases answer
    rw [inverse]
    exact a.exactBytes read
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨_, _⟩, got, done⟩ := Option.map_eq_some_iff.mp ok
    cases done
    simp [a.extend got extra]

/-- Additional value checks never influence the interpretation of bytes. -/
def restrict (a : Codec α) (allowed : α → Bool) : Codec α where
  pack := a.pack
  read input := (a.read input).filter fun p => allowed p.1
  exactBytes ok := a.exactBytes (Option.filter_eq_some_iff.mp ok).1
  extend := by
    intro src _ _ ok extra
    obtain ⟨got, valid⟩ := Option.filter_eq_some_iff.mp ok
    exact Option.filter_eq_some_iff.mpr ⟨a.extend got extra, valid⟩

/-- A successful variant must put back the very tag used to select
its parser, together with precisely the payload it consumed. -/
structure Arm (pack : α → Bytes) (tag : Nat) where
  /-- Payload reader after consuming the tag. -/
  read : Bytes → Option (α × Bytes)
  /-- Reconstruct the selected alternative, including its tag. -/
  valid : ∀ {src v rest}, read src = some (v, rest) →
    Varint.digits 10 tag ++ src = pack v ++ rest
  /-- The payload is self-delimiting too. -/
  extend : Extensible read

variable {pack : α → Bytes} {tag : Nat}

/-- Unsupported variants consume no successful payloads. -/
def reject : Arm pack tag := ⟨fun _ => none, by nofun, by intro _ _ _ h; contradiction⟩

/-- A variant described by a typed payload and its constructor. -/
def arm (payload : Codec β) (make : β → α)
    (layout : ∀ v, pack (make v) = Varint.digits 10 tag ++ payload.pack v := by intro; rfl) :
    Arm pack tag where
  read src := (payload.read src).map fun (v, rest) => (make v, rest)
  valid := by
    intro src _ _ ok
    obtain ⟨⟨_, _⟩, got, same⟩ := Option.map_eq_some_iff.mp ok
    cases same
    rw [layout, payload.exactBytes got, List.append_assoc]
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨_, _⟩, got, done⟩ := Option.map_eq_some_iff.mp ok
    cases done
    simp [payload.extend got extra]

/-- One tag without a payload. -/
def constant (v : α) (layout : pack v = Varint.digits 10 tag := by rfl) : Arm pack tag :=
  arm empty (fun _ => v) (by intro; simp [layout, empty, literal])

/-- Sum formats cannot fall through an unrecognized tag. -/
def tagged (spell : α → Bytes) (select : (n : Nat) → Arm spell n) : Codec α where
  pack := spell
  read src := do
    let (n, rest) ← Varint.read 10 src
    (select n).read rest
  exactBytes := by
    intro src _ _ ok
    obtain ⟨⟨n, _⟩, got, rest⟩ := Option.bind_eq_some_iff.mp ok
    exact (Varint.exact_prefix got).1.trans ((select n).valid rest)
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨n, _⟩, got, rest⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_, Varint.extend got extra, (select n).extend rest extra⟩

/-- Strict binary flags, discriminating only 0 and 1. -/
def flag : Codec Bool :=
  tagged (fun b => [if b then 1 else 0]) fun
    | 0 => constant false
    | 1 => constant true
    | _ => reject

/-- An explicit presence byte and, for the present case, the value. -/
def optional (a : Codec α) : Codec (Option α) :=
  tagged (fun | none => [0] | some v => 1 :: a.pack v) fun
    | 0 => constant none
    | 1 => arm a some
    | _ => reject

theorem read_all (ok : c.decode raw = some x) : c.read raw = some (x, []) := by
  obtain ⟨⟨_, rest⟩, hit, more⟩ := Option.bind_eq_some_iff.mp ok
  cases rest <;> cases more
  exact hit

/-- No extension of a successful complete input can decode as any
value. In particular changing the final payload cannot hide a suffix. -/
theorem no_extension (ok : c.decode raw = some x) (more : tail ≠ []) :
    c.decode (raw ++ tail) = none := by
  unfold decode
  rw [c.extend (read_all ok) tail]
  cases tail <;> first | contradiction | rfl

/-- Conversely every strict prefix of an accepted message is rejected. -/
theorem no_truncation (ok : c.decode (raw ++ tail) = some x) (more : tail ≠ []) :
    c.decode raw = none := by
  cases pre : c.decode raw with
  | none => rfl
  | some y => rw [no_extension pre more] at ok; contradiction

end Codec
end Blood.Compiler.BIR.Wire
