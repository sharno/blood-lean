# Blood in Lean

This project formalizes a fragment of [Blood's ownership rules 4 and 5](https://github.com/anomalyco/blood/blob/be1e177c24118bc393b188bb0236938d6814425f/docs/features/ownership-spec.md#L50-L61).
**If the checker accepts a command while a view is live, every finite prefix
of the command's execution preserves the value seen through that view.**

## Try it

With [Elan](https://github.com/leanprover/elan) on your PATH, the repository
selects the Lean version in `lean-toolchain`. There are no package dependencies.

```sh
lake build
lake test
lake lint Blood Tests
lake env leanchecker --verbose Blood Tests
```

For a full kernel replay including imported definitions, run
`lake env leanchecker --fresh Tests`. The model only needs Lean's default imports.

Open [Tests.lean](Tests.lean) to change the examples. With a live view of
`game.name`, a call to `advance(mut game)` can write `game.score`. If the
callee instead writes `game.name`, two different checks can reject the call.

| Body writes | Claimed writes | Result |
|---|---|---|
| `score` | `score` | Accepted |
| `name` | `score` | Invalid summary |
| `name` | `name` | Valid summary, live view conflict |
| `score` | Entire record | Valid but too broad to allow this call |

## How the proof works

1. [Model](Blood/Model.lean) describes assignments, sequences, nondeterministic
   branches and calls on nested records. Execution enters actual function
   bodies and records each write as an absolute field path.
2. [Checker](Blood/Checker.lean) takes a proposed list of writes per function.
   A claim for a record covers every field below it. The checker examines
   every body once, using the claims at calls and prefixing them with the
   receiver path. A live view conflicts with a write to itself, an ancestor
   or a descendant.
3. [Soundness](Blood/Soundness.lean) proves `summary_sound` by induction on
   execution steps. Each step's writes and the remaining work stay within
   the previous bounds. This also covers mutually recursive functions that
   never return. `no_conflicting_write` applies the caller's overlap check.
4. [Memory](Blood/Memory.lean) models the root as a tree of records and
   scalar leaves. `view_preserved` proves that reading the protected path
   gives the same result after any sequence of replacements matching the trace.

## Scope

This is a standalone model. The inputs are Lean terms, and the checker
doesn't import Blood source or compiler summaries. The theorem assumes a
single mutable root, no aliases between siblings and a caller-supplied view
that stays live throughout the command. It covers writes to existing paths.
It doesn't prove that every path exists or that execution can always proceed.

The next question is how to derive the protected paths from returned views.
Moves, temporarily empty fields, loan expiry, linear obligations and
concurrency are outside the current model.
