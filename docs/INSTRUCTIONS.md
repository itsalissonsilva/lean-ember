# Fewer instructions on Mathlib

[Lean Ember](../README.md) · [Roadmap](ROADMAP.md) · [Results](RESULTS.md)

The [Arena](https://arena.lean-lang.org/) orders correct checkers by the instructions that they need
for Mathlib. Lean Ember `fa1f93c` needs 923 G. `66c1dc8` needs 60% less on the first 138,459
declarations of Mathlib.

[lojok](https://github.com/pmatos/lojok) (MIT), also in Mojo and with the same design as
[our fast engine](NBE.md), was there on 2026-11-28, at 448 G without a profile-guided build. Since
2026-12-25 it counts 51 G with one, AVX-512 and one thread: 58 G without AVX-512, and 64 G in the
Arena, with 8 threads. Its [log](https://github.com/pmatos/lojok/blob/main/docs/m7-instructions.md) says what each
step saved. Savings below are lojok's, of its total at that time and some on a slice of Mathlib, so
they don't add up. Ours have to be measured.

## Next

Most expected gain first. Counts are in millions, on the first 138,459 declarations of Mathlib, for
lojok `664346b` and for Lean Ember when it takes one field of an instance without the others (branch
`one-field`).

| | Work | Lean Ember | lojok | What to do |
| --- | --- | ---: | ---: | --- |
| 1 | Definitions unfolded | 4.4 | 0.6 | Keep each unfolding with its value: 32% are repeated. Remember where chains of projections end: 61% unfold a projection function. When only one side unfolds (half of the steps), take its normal form, which is kept. Compare each side with forms that the other unfolded through |
| 2 | Pairs compared | 5.2 | 2.2 | Tell from the type of a constant that its applications are no proofs: we compute 1.2 million types to find out, and 89% of the tests say no. Skip arguments that are proofs or not read |
| 3 | Terms checked | 9.1 | 5.6 | One memo entry for the type and the value of a term. Follow a lambda (1.5 million) and its type together, without a value for each binder. Infer shared prefixes once |
| 4 | New records | | | Find the first one made from another through it, without a table |
| 5 | Inductive types | | | Compare exported recursors, without generating them |
| 6 | Cost of each step | | | Constant addresses, ids that are offsets |

A profile-guided build saved lojok 18%, but it changes how the Arena builds Lean Ember: that has to be
decided first.

## Steps

| Step | In lojok | In Lean Ember |
| --- | --- | --- |
| **Reading** | | |
| Don't look up each expression in a table: an export has no repeated ones | nothing alone (69.6 → 70.6 G to read Mathlib, with a parallel commit); finding copies, below, needs a table again | looked up |
| Read the usual lines from one window | 71 → 39 G | yes |
| Compare each id with the expected one; AVX2 tables of line layouts | 39 → 17 G, with the profile-guided build | parses each id and looks it up |
| **Less work** | | |
| Find what is known of a term by the values that it reads (up to 4, or 12 with AVX-512), and share it between copies of the term that differ only in the numbers of their variables | −16%, then −2% | up to 8 values, or the id of their environment; shared between copies |
| Longer sessions and larger memos: 2^25 values, not 2^21 | −4%; the last doubling −0.7%, for 2.4 GB more | 2^21 values |
| Tell from the type of a constant that its applications are no proofs, and skip arguments that are proofs or not read | part of −7%, then −3% | first tries: −3%, with a memo of unfoldings, and −1% |
| Take one field of an instance, or of `fun x => x.1`, without evaluating the others; remember where chains of projections end | part of −7%, then −2% | evaluates all |
| Infer a prefix shared by several applications once | part of −9%, with two steps that we have | only for long applications |
| Compare exported recursors with the constructors, not with generated ones | −2.5% | generates them, in `inductive.mojo` |
| Check declarations in the order of their names | −2.4% | order of the file, as a stream |
| Keep the unfolding of each value; take the normal form of a side if the other does not unfold; compare with up to four forms that the other side unfolded through | comparing with earlier forms, part of 1,534 → 866 G; the normal form, −7% on `init` | no |
| Follow a lambda and its type together | −1% on a slice of Mathlib | a value for each binder |
| Turn definitions unfolded often into rules with compiled results | −1.6%, then −1.6% | no |
| **Cheaper steps** | | |
| Tables and nodes at constant addresses, ids that are offsets, records of 32 bytes, errors that don't pass through each call | −34% and −24%, with others | lists, reached through pointers |
| Find the first record made from another through it, without a table | −1.8% | no |
| Load, hash and compare several values at once | part of −34% with 4; −7% with 16, by AVX-512 | 8, in environments and memos |
| Profile-guided build: LLVM's `opt` and `llc` on the IR of `mojo build --emit llvm` | −18% | no |

## Dropped by lojok

Comparing types before evaluating them; arguments compared from last to first; lazy
evaluation of arguments; one value for all that were proven equal; checking in the order of
dependencies (−6% at first; −0.5% of the steps, less than it cost, once copies were shared).

## Tried in Lean Ember without success

Before trying one of these again, say what has changed since. Results are in instructions on the same
part of Mathlib unless noted, with the date in 2026. It took about 150 G on 12-27, 83 to 73 G on 12-31
and takes 61 G now, so an old 3% may be worth more today. [PARALLEL.md](PARALLEL.md) and
[GPU.md](GPU.md) have their own lists.

| Tried | Result | Again? |
| --- | --- | --- |
| Tell from types what is no proof, and keep unfoldings (12-27) | −3% | yes, steps 1 and 2 |
| Skip arguments that are proofs or not read (12-27) | −1.3%; delicate for soundness | yes, step 2 |
| The normal form of the other side, only if one is a constructor (12-31) | −0.25%; −0.7% on `init` | yes, for all that don't unfold |
| Compare several binders at once, without closures between them (12-31) | −0.5% | no; step 3 is for checking |
| Share results between copies of a term, with linked environments (12-27) | the same, 70% more memory | done since, with values on a stack: −17% |
| Keep checked types when the universe parameters change (12-27) | −2.8%; unsound without checking the parameters | no |
| Nodes of 16 bytes alone (12-27) | nothing; −12 to −14% cycles with the mask of variables in them | done |
| Prefetch the memo entry of the next argument | +2%, and +2.5 to +5% cycles, on `init` | no |
| Trim environments only up to the last changed value | −0.3% | no: another layout now |
| A memo of the types of constants (12-30) | −0.8% | no |
| A memo of sorts, as the one of constants (12-30) | −0.2 to −0.5% | no |
| A larger memo of constants (12-31) | −0.2 to −0.3% | no |
| A smaller memo of values (12-31) | +0.9 to +2.1% | no |
| Find applications by their trimmed environment (12-31) | 9% of the misses would hit | no: found by values now |
| Copy arguments in one go when an application is made (12-30) | worse | no |
| One place that compares types in `check_has_type` (12-31) | +0.7% | no |
| Typed errors in the reader (12-31) | 1% at most | no |
