# Working on this repository

## Compiler builds

Each Blood source checkout grows a `.blood` store of about 3 GB. Nothing cleans it up in a temporary
directory, and one night of rebuilding against new revisions left more than 30 GB behind.

- Keep one work directory per Blood revision, named after its commit, and reuse it. Don't start a new
  timestamped copy when upstream hasn't moved.
- Once `blood-dev` and `std-store` are built, delete `$work/compiler/.blood`. Both work without it, and
  `blood load --stage-only .` rebuilds it from the source.
- When you move to a newer revision, delete the previous work directory. Keep the pinned revision's.
- Commit proofs and probes worth keeping before you delete a work directory.
