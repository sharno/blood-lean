import Blood.Compiler.Effects
import Tests.Fixtures

namespace Blood.Compiler.Tests
open Fixtures

-- All recorded accesses, including both sides of a branch and the body of
-- the countdown loop, must fit the actual per-argument summaries.
example : bodies.length = 28 := by decide
example : bodies.all Body.checkEffects = true := by decide

-- Tamper with individual data supplied by the compiler.
example : { score with changes := [[]] }.checkEffects = false := by decide
example : { score with binders := [.view] }.checkEffects = false := by decide
example : { choose with reads := [choose.reads.flatten, []] }.checkEffects = false := by decide
example : { Fixtures.flip with changes := [[⟨0, [.field 1]⟩]] }.checkEffects = false := by decide
example : { countdown with changes := [[⟨1, []⟩], []] }.checkEffects = false := by decide
example : { countdown with changes := [[⟨0, []⟩], []] }.checkEffects = true := by decide
example : { write with changes := [[⟨0, [.deref]⟩]] }.checkEffects = false := by decide

private def game : Path := [⟨"game"⟩]

example : score.claims (fun _ => game) .change = [game ++ [⟨"1"⟩]] := by decide
example : avoids (game ++ [⟨"1"⟩]) (score.claims (fun _ => game) .change) = false := by decide

-- Concrete instance of the public theorem on the exported loop body.
example {before after : Value} {trace : List Path}
    (changes : Changes countdown (fun _ => game) trace)
    (writes : ApplyWrites before trace after) :
    after.read (game ++ [⟨"0"⟩]) = before.read (game ++ [⟨"0"⟩]) :=
  exported_view_preserved (by decide) (by decide) changes writes

-- Only the fact rows distinguish these two exports. The first function
-- projects a linear token and the second projects an ordinary token.
example : getToken.blocks = getPlain.blocks := by decide
example : getPlain.origins = [[⟨[], .view, [.storage 0 [.field 1]]⟩]] := by decide
example : getToken.origins = [[⟨[], .view, [.storage 0 [], .held 0 [.field 1]]⟩]] := by decide

end Blood.Compiler.Tests
