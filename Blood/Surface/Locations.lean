import Blood.Surface.Lex

namespace Blood.Surface

/-- A source function with one-based inclusive line numbers. -/
structure Site where
  /-- Name at the head of the declaration. -/
  name : String
  /-- First line. -/
  first : Nat
  /-- Line of the matching closing brace. -/
  last : Nat
deriving DecidableEq, Repr

/-- We track nesting only within bodies. This also finds methods
inside an implementation, regardless of visibility and attributes. -/
private inductive Phase where
  | outside
  | keyword (first : Nat)
  | named (first : Nat) (name : String)
  | body (first : Nat) (name : String) (depth : Nat)

private abbrev Index := Phase × List Site

private def advance (line : Nat) (index : Index) (token : Token) : Option Index :=
  let (phase, done) := index
  match phase, token with
  | .outside, .word "fn" => some (.keyword line, done)
  | .outside, _ => some index
  | .keyword first, .word name => some (.named first name, done)
  | .keyword _, _ => none
  | .named first name, .punct '{' => some (.body first name 0, done)
  | .named .., .punct '}' | .named .., .punct ';' | .named .., .word "fn" => none
  | .named .., _ => some index
  | .body first name depth, .punct '{' => some (.body first name (depth+1), done)
  | .body first name 0, .punct '}' => some (.outside, ⟨name, first, line⟩ :: done)
  | .body first name (depth+1), .punct '}' => some (.body first name depth, done)
  | .body .., .word "fn" => none
  | .body .., _ => some index

private def readLine (index : Index) (line : List Char × Nat) : Option Index := do
  (← lex (String.ofList line.1)).foldlM (advance line.2) index

/-- Derive the locations of named definitions from a whole file. Every
line is lexed, including those between definitions. Nested functions,
unsupported tokens and incomplete bodies cause rejection. This locates
the inputs to the parser, which checks their actual syntax separately. -/
def locateLines (lines : List (List Char × Nat)) : Option (List Site) := do
  let (.outside, result) ← lines.foldlM readLine (.outside, []) | none
  return result.reverse

/-- Partition the complete sequence, including the final suffix.
A cut in the middle of a definition makes the corresponding scan fail.
Cuts reduce peak memory when using the kernel to check large files. -/
def sections {α : Type} : List Nat → List α → List (List α)
  | [], xs => [xs]
  | n :: ns, xs => xs.take n :: sections ns (xs.drop n)

theorem sections_flatten {α : Type} (ns : List Nat) (xs : List α) :
    (sections ns xs).flatten = xs := by
  induction ns generalizing xs with
  | nil => simp [sections]
  | cons n ns ih => simp [sections, ih]

/-- One-based, including lines without declarations. -/
def numbered (source : String) := (source.toList.splitOn '\n').zipIdx 1

/-- Locate all definitions. Each section must close every body it opens. -/
def locations (source : String) (cuts : List Nat := []) : Option (List Site) := do
  return (← (sections cuts (numbered source)).mapM locateLines).flatten

end Blood.Surface
