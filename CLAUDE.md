# CLAUDE.md

## Package name

The base package name is `dev.binaryinfinity`. The app's namespace and application id are
`dev.binaryinfinity.puzzles`, and its Kotlin sources live under `dev/binaryinfinity/puzzles/`.
This replaces the earlier `io.github.bamapookie`, which should not be used.

## Commit history

Keep the history semi-linear: rebase a branch onto the tip of its target, then merge it with a
merge commit (`git merge --no-ff`). Do not merge the target into a branch to bring it up to date;
rebase the branch instead.
