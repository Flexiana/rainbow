# What you have to trust

A proof checked by Rainbow is exactly as trustworthy as the code that checked it.
This file lists that code. Everything not on this list is checked BY it: the
mathematics, the tactics that build proofs, the proof search -- a bug anywhere
else produces a rejected proof, never an accepted false one.

## The kernel: 1,712 lines

| file | lines | role |
|---|---|---|
| `src/rainbow/kernel.clj` | 1274 | type checking, definitional equality, reduction, natural-number literals and the six native nat operations, inductive types and recursors, universe levels; refuses a content id that already names different content |
| `src/rainbow/term.clj` | 324 | the term language: binders, substitution (skipping subterms with nothing to change), de Bruijn indices, universe-level equivalence |
| `src/rainbow/environment.clj` | 48 | declarations stored by content id; name resolution |
| `src/rainbow/canonical.clj` | 66 | canonical encoding and the content hash that names every declaration; refuses strings that are not well-formed UTF-16 |
| **total** | **1712** | |

The size is pinned: a release test (`v1_release_test`) fails if these four files
change length, so growth in the trusted base is always a visible, deliberate
decision. 1.1.0 grew it from 1,198 lines (1.0.1; the 1.0.0 tag had 1,200) to make checking 24-123x faster: native
natural-number arithmetic pinned to six definitions by content id (each tested against
the definition's own unary reduction), and substitution that skips unchanged subterms.
1.4.2 grew it to 1,471 lines with two soundness fixes for inductive types (see the CHANGELOG):
constructor fields are checked against the inductive type's universe, and a proposition with
two or more constructors can no longer be eliminated into a larger universe.
1.4.4 grew it to 1,548 lines: universe levels are compared by value (`term/level-equivalent?`,
so correct proofs are no longer refused over an incomplete level normal form), and constructors
and recursors carry the axioms their types mention.
1.5.0 grew it to 1,661 lines with lazy conversion in type checking: `check*` first compares types
by head reduction, congruence on equal heads and one-at-a-time unfolding, and falls back to the
unchanged full-normalisation comparison when that fails.
1.5.2 grew it to 1,706 lines to make content ids name one declaration each (see the CHANGELOG):
the canonical encoding refuses strings that are not well-formed UTF-16, and adding a declaration or
an inductive type whose content id already names different content is refused.
1.5.5 grew it to 1,712 lines with a soundness fix (see the CHANGELOG): a de Bruijn shift that
removes binders refuses a variable bound by one of them, so eta contraction can no longer capture a
variable; and an axiom whose type uses other axioms passes them on to the declarations that use it.

The nested inductive-binder identity repair changes content IDs for affected
blocks. Earlier kernels could conflate distinct field types and accept an
axiom-free proof of False. Rebuild affected blocks and their dependents, and
replay proof artifacts with the repaired kernel; a pre-repair pass is not a
soundness clearance. Unaffected IDs retain their encoding. Regression tests
exercise the original false-proof construction and require its rejection.

## Below the kernel

The kernel itself runs on, and so trusts:

- the Clojure reader and compiler, and the JVM;
- SHA-256 as implemented by the JDK (content ids; a collision would let two
  declarations share a name).

## What is NOT trusted

- **Tactics** (the ring normalisers for naturals and rationals, the `Bool.rec`
  case-split helpers): they build proof terms, which the kernel then checks. A
  wrong tactic yields a rejected term.
- **Elaboration** (`rainbow.elaborate`): it turns surface syntax into terms; the
  kernel checks the result.
- **Checkpoints**: a checkpoint is a list of declarations, and replaying one
  re-checks every declaration with the kernel. Replay refuses a declaration the
  kernel rejects, a declaration missing from the store, and a checkpoint id or
  environment id that differs from the one recorded in the file, which catches
  an edit to the checkpoint or to a store entry that leaves the recorded ids as
  they were. Those ids are not tamper evidence: anyone can recompute them. An
  edit that rewrites them and keeps every declaration well typed replays: a
  checkpoint with a declaration removed replays to a different environment id,
  and one edited to change what a name refers to replays to the same
  environment id with a different names id (CHANGELOG 1.4.4, A1). Such an edit
  shows only as an environment id or names id that differs from the one a claim
  cites. Within one process, `load-checkpoint` replays a file the first time it
  is loaded and then reuses that result for the same path and last-modified
  time, so a store entry changed in between is not seen; each `lein` command is
  a new process.
- **Axioms** are not hidden. A logical principle (for example a classical one)
  enters only as an explicit axiom declaration (`rainbow.math.profile`), and
  every theorem's axiom profile -- the axioms it transitively depends on -- is
  computed by the kernel (`kernel/axioms`). `lein verify` prints it per theorem,
  and the tests assert each covered theorem's profile. Most are empty; those that
  are not (classical, proof-irrelevance and extensionality theorems) are named with
  their axioms.

## Beyond Level 3

A claim that a running program is correct (Levels 4-6, see
`doc/maturity-levels.md`) trusts more than the kernel: the meaning of the source
and target languages, the printer between proved terms and executable text, the
runtime's arithmetic, and -- for programs that touch the world -- an environment
contract. Each such claim must publish its own list, extending this one.
