import Blood.Compiler.BIR.Wire.Codec

namespace Blood.Compiler.BIR.Wire
namespace Codec
variable {α : Type} {raw tail : Bytes} {xs acc : List α} {c : Codec α} {n : Nat}

/-- Unsigned wire integers. -/
abbrev Word := Fin (2^64)

/-- The word format is a varint of at most ten bytes and 64 bits. -/
def word := bounded (2^64)

/-- The encoded number of elements of a container. -/
def count (items : List α) := Varint.digits 10 items.length

/-- A positional vector, prefixed by an element count. -/
def sequence (a : Codec α) (items : List α) : Bytes :=
  count items ++ items.flatMap a.pack

/-- Tail recursion avoids a call stack proportional to a declared
length. The only cumulative allocation is for successful elements. -/
def readItems (a : Codec α) : Nat → List α → Bytes → Option (List α × Bytes)
  | 0, values, input => some (values.reverse, input)
  | left + 1, values, input => do
    let (v, more) ← a.read input
    readItems a left (v :: values) more

theorem items_exact (ok : readItems c n acc raw = some (xs, tail)) :
    ∃ added, xs = acc.reverse ++ added ∧ added.length = n ∧ raw = added.flatMap c.pack ++ tail := by
  induction n generalizing acc raw with
  | zero =>
    cases ok
    exact ⟨[], by simp⟩
  | succ n ih =>
    rw [readItems] at ok
    obtain ⟨⟨v, more⟩, got, next⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨new, layout, size, bytes⟩ := ih next
    refine ⟨v :: new, by simpa using layout, by simp [size], ?_⟩
    rw [c.exactBytes got, bytes, List.flatMap_cons, List.append_assoc]

theorem items_extend (ok : readItems c n acc raw = some (xs, tail)) (extra : Bytes) :
    readItems c n acc (raw ++ extra) = some (xs, tail ++ extra) := by
  induction n generalizing acc raw with
  | zero => cases ok; rfl
  | succ n ih =>
    rw [readItems] at ok ⊢
    obtain ⟨⟨_, _⟩, got, next⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_, c.extend got extra, ih next⟩

/-- Bound work by the bytes currently available. Stop at the
requested count so short vectors never scan the rest of a module. -/
def room : Nat → Bytes → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: rest => room n rest

theorem room_iff : room n raw = true ↔ n ≤ raw.length := by
  induction n generalizing raw with
  | zero => simp [room]
  | succ n ih => cases raw <;> simp [room, ih]

theorem room_extend (ok : room n raw = true) (extra : Bytes) : room n (raw ++ extra) = true :=
  room_iff.mpr (Nat.le_trans (room_iff.mp ok) (by simp))

/-- Every element format used in a BIR vector occupies at least one
byte. Refuse large claimed counts before entering the reader. -/
def vector (a : Codec α) : Codec (List α) where
  pack := sequence a
  read input := do
    let (len, rest) ← word.read input
    if room len.val rest then readItems a len.val [] rest else none
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨len, rest⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    simp only at more
    split at more <;> try contradiction
    obtain ⟨items, eq, size, data⟩ := items_exact more
    simp only [List.reverse_nil, List.nil_append] at eq
    rw [eq, word.exactBytes got, data, sequence, List.append_assoc, count, size]
    rfl
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨len, rest⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    simp only at more
    split at more <;> try contradiction
    rename_i fits
    refine Option.bind_eq_some_iff.mpr ⟨_, word.extend got extra, ?_⟩
    simp only [room_extend fits extra, ↓reduceIte]
    exact items_extend more extra

/-- Length-delimited bytes, without a sub-parser for individual bytes. -/
def blob : Codec Bytes where
  pack contents := count contents ++ contents
  read input := do
    let (len, rest) ← word.read input
    if room len.val rest then return (rest.take len.val, rest.drop len.val)
    else none
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨len, rest⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    simp only at more
    split at more <;> try contradiction
    rename_i enough
    cases more
    rw [word.exactBytes got, List.append_assoc, count, List.length_take, Nat.min_eq_left (room_iff.mp enough),
      List.take_append_drop]
    rfl
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨len, rest⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    simp only at more
    split at more <;> try contradiction
    rename_i fits
    cases more
    refine Option.bind_eq_some_iff.mpr ⟨_, word.extend got extra, ?_⟩
    simp only [room_extend fits extra, ↓reduceIte, List.take_append_of_le_length (room_iff.mp fits),
      List.drop_append_of_le_length (room_iff.mp fits), Option.pure_def]

/-- Read a complete nested message from exactly the advertised
payload. The inner reader can never consume the following field. -/
def framed (a : Codec α) : Codec α where
  pack x := blob.pack (a.pack x)
  read input := do
    let (frame, rest) ← blob.read input
    let value ← a.decode frame
    return (value, rest)
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨_, _⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, val, answer⟩ := Option.bind_eq_some_iff.mp more
    cases answer
    rw [blob.exactBytes got, exact val]
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨_, _⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, val, answer⟩ := Option.bind_eq_some_iff.mp more
    cases answer
    simp [blob.extend got extra, val]

/-- Prepend a fixed byte sequence without polluting the abstract
syntax with artificial fields for the fixed part. -/
def after (marker : Bytes) (a : Codec α) : Codec α :=
  ((literal marker).pair a).record Prod.snd ((), ·)

/-- Suffix versions and empty tables participate in exactness too. -/
def before (a : Codec α) (marker : Bytes) : Codec α :=
  (a.pair (literal marker)).record Prod.fst (·, ())

/-- Require a conversion to re-encode exactly, for fields represented
by a different domain type such as UTF-8 text. -/
def refineAs [DecidableEq α] {β : Type} (fmt : Codec α) (parse : α → Option β)
    (showAs : β → α) : Codec β where
  pack v := fmt.pack (showAs v)
  read input := do
    let (a, more) ← fmt.read input
    let b ← parse a
    if showAs b = a then return (b, more) else none
  exactBytes := by
    intro input _ _ ok
    obtain ⟨⟨_, _⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, answer⟩ := Option.bind_eq_some_iff.mp more
    split at answer <;> try contradiction
    rename_i same
    cases answer
    rw [same, fmt.exactBytes got]
  extend := by
    intro src _ _ ok extra
    obtain ⟨⟨_, _⟩, got, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, parsed, answer⟩ := Option.bind_eq_some_iff.mp more
    split at answer <;> try contradiction
    rename_i same
    cases answer
    simp [fmt.extend got extra, parsed, same]

/-- String length is in bytes. Ill-formed UTF-8 is never replaced. -/
def text : Codec String :=
  blob.refineAs (fun data => String.fromUTF8? data.toByteArray) (·.toUTF8.toList)

end Codec
end Blood.Compiler.BIR.Wire
