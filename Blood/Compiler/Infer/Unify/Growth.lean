import Blood.Compiler.Infer.Unify.Agreement

namespace Blood.Compiler.Infer.Unify

/-- A change of body and arena that preserves existing rows and every
resolved head. Missing IDs are covered because structural children
may themselves be missing. -/
structure Growth (before after : List Ty) (a b : Arena) : Prop where
  /-- Existing physical type IDs keep their rows. -/
  keep : ∀ {i : Nat} {row : Ty}, before[i]? = some row → after[i]? = some row
  /-- No substitution changed, and a newly allocated ID resolves to itself. -/
  heads : ∀ x, norm after b x = norm before a x

namespace Growth

variable {before mid after : List Ty} {a b c : Arena} {sigs : Signatures}
  {rel : Types.Rel} {x y : TypeId}

theorem refl (nodes : List Ty) (a : Arena) : Growth nodes nodes a a := ⟨id, fun _ => rfl⟩

theorem trans (one : Growth before mid a b) (two : Growth mid after b c) :
    Growth before after a c :=
  ⟨fun h => two.keep (one.keep h), fun t => (two.heads t).trans (one.heads t)⟩

theorem agrees (grow : Growth before after a b) (prior : Agrees before sigs a rel x y) :
    Agrees after sigs b rel x y := by
  induction prior with
  | same => exact .same
  | supplied directed hit => exact .supplied directed (grow.keep hit)
  | expected hit => exact .expected (grow.keep hit)
  | left hit _ ih =>
    apply Agrees.left (grow.keep hit)
    rwa [grow.heads]
  | right hit _ ih =>
    apply Agrees.right (grow.keep hit)
    rwa [grow.heads]
  | shape lhs rhs lc rc label size _ ih =>
    refine .shape (grow.keep lhs) (grow.keep rhs) lc rc label size ?_
    intro p mem
    rw [grow.heads, grow.heads]
    exact ih p mem

/-- A successful comparison remains satisfied after adding rows. -/
theorem fits (grow : Growth before after a b) (prior : Fits before sigs a rel x y) :
    Fits after sigs b rel x y := by
  unfold Fits
  rw [grow.heads, grow.heads]
  exact grow.agrees prior

end Growth
end Blood.Compiler.Infer.Unify
