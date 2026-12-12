# Comparator setup

Machine-checkable verification, with comparator (Lean's `lake comparator`, formerly
[leanprover/comparator](https://github.com/leanprover/comparator)),
that this repository proves the headline results claimed in [`formalization.yaml`](../formalization.yaml)
without having to read or trust the Lean development in `Khurana2026Test/`.

**Status.** Phase 1 (2026-12-12): every challenge is generated and compiles; none is proved yet,
and `scripts/comparator-verify.sh` has not been run.

Each challenge is one file that imports modules of LMLExplore, LML, Tau Ceti and Mathlib only (those
the project uses), no project modules and no sibling helpers.

## The trust story

For each headline theorem `Khurana2026Test.<name>` there is a challenge file `Challenge_<name>.lean` and a
config `<name>.json`; the list is `targets.txt`:

| paper result | challenge(s) |
|---|---|
| Lemma2_2 | `lemma_2_2` |
| Lemma3_1 | `lemma_3_1` |
| Lemma3_2 | `lemma_3_2` |
| Proposition3_3 | `proposition_3_3` |
| Theorem3_4 | `theorem_3_4` |
| Proposition4_1 | `proposition_4_1` |
| Proposition4_2 | `proposition_4_2` |
| Proposition4_3 | `proposition_4_3` |
| Theorem5_1 | `theorem_5_1` |
| RunningExampleConcavification | `running_example_concavification` |
| RunningExampleNonBorel | `running_example_non_borel` |
| Example6_1 | `example_6_1` |
| Example6_2 | `example_6_2` |
| Example6_3 | `example_6_3` |
| Example6_4 | `example_6_4` |
| Example6_4 | `example_6_4_interval` |
| Example6_4 | `example_6_4_dirac` |
| Example6_5 | `example_6_5` |

Each challenge states the theorem with `sorry`, with every definition of the project that the
statement rests on copied verbatim from its source by
[challenge-gen](https://github.com/LeanTrustBuilders/challenge-gen); the definitions of
LMLExplore, LML, Tau Ceti and Mathlib that it uses are imported. A reader checks the *statement*
(the challenge file) by hand and lets comparator check that the project proves exactly it, with
no axioms beyond `propext`, `Classical.choice` and `Quot.sound`, the proofs replayed through the
kernel. The config also lists the lemmas the definitions use, left `sorry` in the challenge and
proved by the project, and the theorems Lean makes of the proofs inside definitions.

## Regenerating and running

`scripts/make-challenges.py` regenerates every challenge and config from `targets.txt`;
`lake build Comparator` checks that they compile; `scripts/comparator-verify.sh [--insecure]`
runs comparator on every config (see the script header for the sandbox requirements).
