import Blood.Compiler.Callback.View
import Tests.Fixtures

namespace Blood.Compiler.Callback.View.Tests
open Fixtures

private def accepted (caller : Procedure) := (verify readers caller 120).isSome

example : readers.length = 10 := by decide
example : forwards passView (.withView 1 2) = true ∧ forwards fetchView .closed = true :=
  by decide
example : (readers.drop 2).all accepted = true := by decide

private def choice : Verified readers pickByLen := (verify readers pickByLen 120).get (by decide)

example {args : Arguments} : ∃ inner, choice.plan.wiring.Binds args inner ∧
    Covers (pickByLen.outer.body.claims args .read) (choice.plan.body.claims inner .read) := by
  obtain ⟨inner, bindings⟩ := choice.plan.wiring.binds args
  exact ⟨inner, bindings, choice.covers bindings .read⟩

-- Reconstruct the actual alternatives from the verified post-states.
private def sources (caller : Procedure) : Option (List Borrow) :=
  (verify readers caller 120).map Verified.sources

example : sources echoView = some [⟨[], .held (slot 0)⟩] := by decide
example : sources callClosed = some [⟨[], .held (slot 0)⟩] := by decide
example : sources pickCaptured = some [⟨[], .storage ⟨.local 0, [.field 1]⟩⟩] := by decide

-- The driver summary admits both alternatives. This literal ignores its
-- argument, so the actual source can only be the second enclosing formal.
example : ignoreView.outer.body.listedAt [] (.held (slot 0)) = true ∧
    sources ignoreView = some [⟨[], .held (slot 1)⟩] := by decide

/-- Certificate for the compiler graph whose closure ignores its view argument. -/
def ignored : Verified readers ignoreView := (verify readers ignoreView 120).get (by decide)

-- For every return of the actual inner graph, the concrete origin is the
-- caller's second held loan. The first input may even alias the second.
theorem captured_only {outer inner : Arguments} {labels : Place → Nat} {i t : Nat}
    {block : Block} {st out : Store Nat} (binds : ignored.plan.wiring.Binds outer inner)
    (ran : Arrives ignored.plan.body runBlock (ignored.plan.body.start labels) i st)
    (found : ignored.plan.body.blocks[i]? = some block) (done : runBlock block st = some out)
    (returned : block.term = .ret t) (held : Path → Path) (indices : Indices) :
    ∃ src, Store.fetch (temp t) out = some (.loan src) ∧
      src.location inner held indices = some (held (outer 1)) := by
  obtain ⟨_, src, dst, got, _, member, _, same⟩ := ignored.view binds ran found done returned
  have only : ignored.sources = [⟨[], .held (slot 1)⟩] := by decide
  simp only [only, List.mem_singleton, Borrow.mk.injEq, true_and] at member
  subst dst
  obtain ⟨path, origin, outerEq⟩ := same held indices
  simp [Lender.location, Place.location, slot] at outerEq
  exact ⟨src, got, by simpa [← outerEq] using origin⟩

private def only (p : Procedure) (src : Source) : Procedure :=
  let d := p.outer
  {p with outer := {d with body := {d.body with origins := [[⟨[], .view, [src]⟩]]}}}

-- Removing a feasible alternative is rejected, removing a spurious one passes.
example : accepted (only ignoreView (.held 1 [])) = true := by decide
example : accepted (only ignoreView (.held 0 [])) = false := by decide
example : accepted (only pickByLen (.held 0 [])) = false := by decide
example : accepted (only pickByLen (.held 1 [])) = false := by decide
example : accepted (only cutByLen (.held 1 [])) = false := by decide
example : accepted (only pickCaptured (.storage 0 [.field 0])) = false := by decide
example : (verify [passView] callClosed 120).isSome = false := by decide

end Blood.Compiler.Callback.View.Tests
