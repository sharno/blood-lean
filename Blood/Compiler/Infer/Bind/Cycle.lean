import Blood.Compiler.Infer.Bind.Install

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

namespace Installs
open Relation

/-- Following a pre-existing occurrence after the write ends with
one extra edge back to the new target. This path is nonempty even
when the occurrence was a direct reference. -/
theorem back_edge (put : Installs a b r t) (free : Free a r r k)
    (mention : Mentions nodes a r y) : TransGen (Dependency nodes b) t y := by
  induction mention with
  | here hit h =>
    obtain ⟨_, _, path, _⟩ := h
    obtain ⟨_, kept⟩ := put.classes.paths path
    exact .single (.binding hit kept put.assigned)
  | child head hit mem _ ih =>
    have climb := ih.tail (Dependency.child hit mem)
    cases head with
    | concrete => exact climb
    | unbound _ _ _ _ back =>
      rw [back] at hit
      obtain rfl := Option.some.inj hit
      contradiction
    | bound row path slot => exact climb.tail (put.old free (.binding row path slot))

theorem impossible (put : Installs a b r t) (free : Free a r r k)
    (mention : Mentions nodes a r t) (after : Acyclic nodes b) : False := by
  have no : ∀ z, ¬ TransGen (Dependency nodes b) z z := by
    intro z
    exact WellFounded.induction (C := fun x => ¬ TransGen (Dependency nodes b) x x)
      (WellFounded.transGen after) z fun u ih self => ih u self self
  exact no t (put.back_edge free mention)

/-- The subgraph descending from the target does not touch a changed
class. Well-founded induction therefore proves accessibility there first. -/
theorem unchanged (put : Installs a b r t) (valid : Ready nodes a) (free : Free a r r k)
    (wf : Acyclic nodes a) (absent : ¬ Mentions nodes a r y) : Acc (Dependency nodes b) y := by
  revert absent
  refine WellFounded.induction (C := fun x => ¬ Mentions nodes a r x → Acc (Dependency nodes b) x) wf y ?_
  intro parent ih absent
  refine .intro _ ?_
  intro child edge
  rcases put.classify valid free edge with old | ⟨_, mention⟩
  · exact ih child old (fun below => absent (old.mentions valid below))
  · exact False.elim (absent mention)

/-- Every new dependency points to that accessible target. The second
induction now extends the result to the entire type table. -/
theorem acyclic (put : Installs a b r t) (valid : Ready nodes a) (free : Free a r r k)
    (wf : Acyclic nodes a) (absent : ¬ Mentions nodes a r t) : Acyclic nodes b := by
  have target := put.unchanged valid free wf absent
  refine WellFounded.intro ?_
  intro y
  refine WellFounded.induction wf y ?_
  intro parent ih
  refine .intro _ ?_
  intro child edge
  rcases put.classify valid free edge with old | ⟨rfl, _⟩
  · exact ih child old
  · exact target

/-- Exact criterion for a proposed write. No condition on the syntactic
order, depth or multiplicity of children is needed. -/
theorem acyclic_iff (put : Installs a b r t) (valid : Ready nodes a) (free : Free a r r k)
    (wf : Acyclic nodes a) : Acyclic nodes b ↔ ¬ Mentions nodes a r t :=
  ⟨fun after found => put.impossible free found after, put.acyclic valid free wf⟩

end Installs
end Blood.Compiler.Infer
