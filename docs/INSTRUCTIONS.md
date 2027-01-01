# Fewer instructions on Mathlib

[Lean Ember](../README.md) · [Roadmap](ROADMAP.md) · [Results](RESULTS.md)

The [Arena](https://arena.lean-lang.org/) orders correct checkers by the instructions that they need
for Mathlib. Lean Ember `fa1f93c` needs 923 G; `ab4f4f4` about half, by a slice of Mathlib.

[lojok](https://github.com/pmatos/lojok) (MIT), also in Mojo and with the same design as
[our fast engine](NBE.md), was there on 2026-11-28, at 448 G without a
profile-guided build, and counts 51 G since 2026-12-25 (64 G in the Arena). Its
[log](https://github.com/pmatos/lojok/blob/main/docs/m7-instructions.md) says what each step saved.
Savings below are lojok's, of its total at that time, so they don't add up. Ours have to be measured.

## Steps

| Step | In lojok | In Lean Ember |
| --- | --- | --- |
| **Reading** | | |
| Don't look up each expression in a table: an export has no repeated ones | reading Mathlib 71 → 39 G, with the next one | looked up |
| Read runs of lines in one loop, comparing each id with the expected one; AVX2 tables of line layouts | 39 → 17 G | one line at a time |
| **Less work** | | |
| Find what is known of a term by the values that it reads (up to 4, later 12), and share it between copies of the term that differ only in the numbers of their variables | −16%, then −2% | found by environment; a first try at copies saved nothing |
| Longer sessions and larger memos: 2^25 values, not 2^21 | −4% from 2^23 on | 2^21 values |
| Tell from the type of a constant that its applications are no proofs, and skip arguments that are proofs or not read | part of −7%, then −3% | first tries: −3% and −1% |
| Take one field of an instance, or of `fun x => x.1`, without evaluating the others; remember where chains of projections end | part of −7%, then −2% | evaluates all |
| Infer a prefix shared by several applications once | part of −15% | only for long applications |
| Compare exported recursors with the constructors, not with generated ones | −2.5% | generates them, in `tc.mojo` |
| Check declarations in the order of their names | −2.4% | order of the file, as a stream |
| Turn definitions unfolded often into rules with compiled results | −1.6%, then −1.6% | no |
| **Cheaper steps** | | |
| Tables and nodes at constant addresses, ids that are offsets, records of 32 bytes, errors that don't pass through each call | −34% and −24%, with others | lists, reached through pointers |
| Load, hash and compare 4 or 16 values at once | −7% | one at a time |
| Profile-guided build: LLVM's `opt` and `llc` on the IR of `mojo build --emit llvm` | −18% | no |

## Dropped by lojok

Comparing types before evaluating them; arguments compared from last to first; lazy
evaluation of arguments; one value for all that were proven equal; checking in the order of
dependencies.
