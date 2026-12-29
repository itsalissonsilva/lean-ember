# Results

## Lean 4.38.0-rc1 fast engine

The [fast engine](NBE.md) checks full Mathlib in 30% of the time of the base engine
(`--engine base`), with slightly less memory. Smaller exports gain less time and take up to
0.3 GiB more. Both engines accept every declaration of the four exports.

| Export | Declarations | Base | Fast | Fast, `--jobs 4` | Base peak RSS | Fast peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Mathlib | 820,355 | 1,028 s | 306 s | 160 s | 4.92 GiB | 4.71 GiB |
| CSLib | 476,170 | 213 s | 94.6 s | 45.8 s | 2.19 GiB | 2.47 GiB |
| Std | 120,898 | 35.8 s | 24.0 s | 11.5 s | 0.74 GiB | 0.99 GiB |
| Init | 68,493 | 20.3 s | 12.6 s | 6.1 s | 0.41 GiB | 0.64 GiB |

One run each with revision `0e1053c` and Mojo 1.3.0, on GitHub runners (4 virtual CPUs, 16 GB,
AMD EPYC 7763). Peak RSS is with one job. The exports come from the Arena's scripts.

### Huge pages

The times above are from before the large tables were in huge pages. Mean of two runs of each
build on the same GitHub runner, with the fast engine (Mathlib on an AMD EPYC 9V45, the others on
a 7763):

| Export | 1 job, before | 1 job, after | `--jobs 4`, before | `--jobs 4`, after |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 294 s | 242 s | 122 s | 112 s |
| CSLib | 105 s | 86.5 s | 49.3 s | 43.5 s |
| Std | 21.8 s | 17.9 s | 10.5 s | 9.5 s |
| Init | 11.4 s | 9.3 s | 6.0 s | 5.0 s |

Peak RSS with one job grows by at most 1%, and instructions by 1% (base engine: 2%). The gain is
for systems that give huge pages only on request, as these runners do. Elsewhere the checker does
not ask.

### Expression table

Keeping an expression in the table next to its newest operand came after the huge pages, and is
not in the times above. Measured in the same way (Mathlib on an AMD EPYC 9V45, the others on a
7763):

| Export | 1 job, before | 1 job, after | `--jobs 4`, before | `--jobs 4`, after |
| --- | ---: | ---: | ---: | ---: |
| Mathlib | 238 s | 226 s | 108 s | 96.2 s |
| CSLib | 78.8 s | 75.5 s | 40.0 s | 37.6 s |
| Std | 16.9 s | 16.0 s | 8.7 s | 8.3 s |
| Init | 8.7 s | 8.2 s | 4.8 s | 4.4 s |

With one job, the two rounds of Mathlib differed: 9.5% and 0.7% less time. Reading alone takes 24%
to 33% less. A lookup reads more slots, but in fewer cache lines: on `init` instructions grow by 2%
(base engine: 14%, yet in fewer cycles in each of three noisy comparisons).

### Instructions and the Arena

The runners have no instruction counter. On a laptop, with the Lean 4.36.0 exports, the base
engine takes 90.1 billion instructions on `init` and 151.8 on `std`, and the fast engine 29.9
and 55.7.

The [Arena](https://arena.lean-lang.org/) measured the earlier revision `fa1f93c` on 27 December
2026: 295 s and 923 billion instructions on Mathlib, and no wrong verdict in 514 tests.

On the Arena's 492 small tests of 26 December 2026, both engines originally gave 491
correct verdicts and declined `bad/bugs/nat-pow-huge`. The fast engine took about 4%
longer overall on these tests.

The sole decline at `b6b2359` was a claim that `2^(2^64) = 0` by reflexivity. Lean
rejects the proof because evaluating the power requires an exponent that fits in 32 bits.
After matching that verdict, Lean Ember passed all 492 tests locally.

## Lean 4.38.0-rc1 full Mathlib on `d22832c`

Lean Ember accepted all **820,355 declarations** in the Arena Mathlib export.
The file matched the Arena's SHA-256 digest and contained 118,667,316 lines
in 6,744,548,877 bytes. The [development guide](DEVELOPMENT.md#reproduce-the-benchmarks)
gives the pinned revision and commands to reproduce the export.

| Measurement | Local result |
| --- | ---: |
| Retired user-space instructions | 3,937,572,504,910 |
| Peak RSS | 5.87 GiB |
| Wall time including startup and cleanup | 5,387.34 s |
| Checking declarations | 4,821.02 s |
| Reading the export | 334.32 s |

The run used Mojo 1.3.0 on an Intel Core i7-8650U under Ubuntu 24.04 on WSL 2.
The hardware counter ran for the entire measurement. This machine exceeded the
[Arena wall-time limit](https://arena.lean-lang.org/test/mathlib/) of 4,120 seconds.
We let the checker finish to measure the full workload.

The [Arena results](https://arena.lean-lang.org/results.json) published on
20 December 2026 at 02:01 UTC ranked v0.1.0 fourth of nine with 4,933,653,063,644
instructions. The local count for `d22832c` falls between `con-ron` (3.495 trillion)
and `con-agua` (4.032 trillion). That would place Lean Ember third if the Arena
runner finishes within the limit, records a similar count and finds no wrong
verdicts. The gap to `con-agua` is 2.3%. The local counter excludes kernel
instructions and the [Arena runner](https://github.com/leanprover/lean-kernel-arena/blob/b9da16e87de6b4e4763508e0c635a29c22e47608/lka.py#L502)
requests the full instruction count. The comparison includes all optimizations
since v0.1.0.

All 444 small Arena cases returned the same verdicts as `734b09f`, with
443 correct and one decline on `bad/bugs/nat-pow-huge`. The local suite used a
2,400-second timeout per case. `beta-ladder` took 42.4 seconds during the suite
and 13.4 seconds when repeated without the other tests, against a 40-second
limit. All 34 project regression cases and 31 streaming tests passed.

## Lean 4.38.0-rc1 nested lambdas

The [Arena app-lam test](https://github.com/leanprover/lean-kernel-arena/blob/b9da16e87de6b4e4763508e0c635a29c22e47608/tests/perf/app-lam.yaml)
passes the same lambda twice at each of 4,000 levels. Delaying substitution
across those calls cut retired user-space instructions by 98.8%. Both builds
accepted all 22 declarations.

| Build | Instructions | Peak RSS | Wall time |
| --- | ---: | ---: | ---: |
| `734b09f` | 16,429,396,388 | 2,448.7 MiB | 106.79 s |
| `d22832c` | 196,206,076 | 28.1 MiB | 0.13 s |

Each build ran once under WSL 2 on the same Intel Core i7-8650U with Mojo
1.3.0 and the same input. Linux `perf_event_open` counted user-space
instructions. Mathlib preparation ran concurrently, so wall time also
reflects differences in system load.

## Lean 4.38.0-rc1 CPU optimizations

Both v0.1.0 and `734b09f` accepted all 68,493 declarations in Init and all 120,898
in Std. The optimized checker used about a quarter fewer instructions on each
export. Peak memory increased by 6.6 MiB on Init and 4.0 MiB on Std.

| Export | v0.1.0 instructions | `734b09f` instructions | Reduction | v0.1.0 peak RSS | `734b09f` peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Init | 187,096,022,802 | 138,570,284,316 | 25.9% | 399.7 MiB | 406.4 MiB |
| Std | 302,739,920,327 | 227,152,666,215 | 25.0% | 733.0 MiB | 737.1 MiB |

Each build ran once per export with Mojo 1.3.0 on an Intel Core i7-8650U under
Ubuntu 24.04 on WSL 2. Both inputs matched the [Arena hashes](https://arena.lean-lang.org/results.json).
The baseline used Linux `perf_event_open` and the optimized build used `perf stat`
to count retired user-space instructions. On the Init prelude the two methods
agreed within 0.2% for each binary. Other tests ran concurrently, so the table
omits wall time.

The 444 small Arena exports gave 443 correct verdicts and the same decline as
v0.1.0 on `bad/bugs/nat-pow-huge`. The checker also passed all 238 cases in the
pinned CI suite and all 34 project regression cases. The local runs allowed
2,400 seconds per case to check verdicts on this machine.
Three stress tests exceeded their [published limits](https://arena.lean-lang.org/results.json)
while other jobs were running on the same machine. `app-lam` took 186 seconds
against a limit of 70, `magma-list-deep-n36` took 428 against 360, and
`magma-list-pair-n21` took 266 against 240. These are local timings.

An isolated run of `app-lam` accepted all 22 declarations in 81 seconds including
profiling overhead, with peak RSS of 2.39 GiB. Of the user-space instructions
sampled by `perf record`, 38.8% fell in `ExprStore.intern`, 37.2% in
`ExprStore._inst1` and 20.7% in `ScratchMap.put`. This profile led to the
[nested lambda optimization](#lean-4380-rc1-nested-lambdas).

The [discarded argument chain](https://github.com/leanprover/lean-kernel-arena/blob/990640a2f18a6985ab6bf4b2460f914a21e0ea80/tests/perf/discarded-argument-chain.yaml)
completed in 62 ms in the suite and used 76.0 million instructions in a separate run.

The checker delays substitution while checking dependent applications, reuses
closed types across declarations, and records temporary hash slots for rollback.
It also consumes lambda arguments when unfolding definitions and decodes the
usual application record directly. The [architecture notes](ARCHITECTURE.md#applications-and-reduction)
explain the cache and reduction rules. See the [development guide](DEVELOPMENT.md#reproduce-the-benchmarks)
to repeat the comparison. The Mathlib result below is for the earlier build.

## Lean 4.38.0-rc1 baseline

Lean Ember accepted all 820,355 declarations in the full Arena Mathlib export with Mojo
1.3.0. The export contains 118,667,316 lines and matched the Arena's published SHA-256
digest. The native run took 1,657.32 seconds and peaked at 5.88 GiB of resident memory
on an AMD EPYC 7763. The Arena allows 4,120 seconds for this test.
[Mathlib test](https://arena.lean-lang.org/test/mathlib/) ·
[Native run](https://github.com/itsalissonsilva/lean-ember/actions/runs/50549918537/artifacts/17335727472)

DynamoRIO counted **5,017,959,230,782 user-space instructions** on a separate run of
the same checker revision and export. The runner lacked hardware instruction counters,
and the profiler ran with Linux restartable sequences disabled.
[Instruction-count run](https://github.com/itsalissonsilva/lean-ember/actions/runs/50553877608/artifacts/17339176553)

The 444-case Arena suite returned 443 correct verdicts, zero wrong verdicts, and one
decline for a `Nat.pow` exponent outside the supported range. The previous `main`
revision, `3e71326`, returned 316 correct verdicts, 127 wrong verdicts, and one
decline. It stopped at `Nat.le` on Mathlib. The compatibility measurements used
validation commit
[`37afa11`](https://github.com/itsalissonsilva/lean-ember/commit/37afa116561f5653d164d2ffdc66e81f6c0aeff0).
[Suite results](https://github.com/itsalissonsilva/lean-ember/actions/runs/50549918537/artifacts/17335301851) ·
[Previous main baseline](https://github.com/itsalissonsilva/lean-ember/actions/runs/50543672960)

## Lean 4.36.0 measurements

All numbers are measured, not projected. Machine: Windows 11 laptop, WSL 2 Ubuntu 24.04, 8
logical cores, 15 GB RAM, AVX2; Mojo 1.2.0. Official checker: `leanchecker` from Lean
v4.36.0 (the Arena round's Lean version), on the same machine and files. This machine is
about 5× slower than the Arena runner (official `init`: 233.7 s here, 46.7 s on the Arena),
so only same-machine ratios are meaningful. Background load varied between runs; treat small
differences as noise. Later measurements, marked as such, come from a second machine
(native Linux).

## Correctness: Arena suite (all tests under 10 MB: 140 good + 98 bad)

Last full run (build with flat hash maps, 300 s timeout, 6 parallel jobs):

| Set | Group | Correct | Wrong | Declined | Timeout |
| --- | --- | ---: | ---: | ---: | ---: |
| bad | bugs | 38 | 0 | 0 | 0 |
| bad | other | 5 | 0 | 0 | 0 |
| bad | perf | 8 | 0 | 0 | 0 |
| bad | tutorial | 47 | 0 | 0 | 0 |
| good | bugs | 3 | 0 | 0 | 0 |
| good | corner-cases | 1 | 0 | 0 | 0 |
| good | init-prelude | 1 | 0 | 0 | 0 |
| good | other | 5 | 0 | 0 | 0 |
| good | perf | 31 | 0 | 0 | 5 |
| good | tutorial | 94 | 0 | 0 | 0 |

**233 / 238 correct, 0 wrong, 0 declined.** Every bad test is rejected. The five timeouts
are `perf/` stress tests built to punish the reference algorithm this checker follows
(`grind-field-kernel-cancel`, `magma-list-deep-n36`, `magma-list-pair-n21`,
`unfold-before-literal`, `unfold-before-literal-fallback`).

The latest source (with store rollback) passes all 141 `tutorial/` and 41 `bugs/` tests; the
full-suite rerun was still in progress when this was written.

**Latest full run** (zero-copy reader + scratch maps build, 4 parallel jobs): **237 / 238
correct, 0 wrong, 0 declined**; only `perf/magma-list-deep-n36` timed out (300 s).

## Large test: `init` (Lean core, 58,547 declarations, 348 MB, 6.5 M lines)

| Checker | Verdict | Wall | Peak RSS |
| --- | --- | ---: | ---: |
| official `leanchecker` v4.36.0 | accept | 233.7 s | 610 MB |
| Lean Ember, flat hash maps build | accept | 330.7 s (checking 260 s, reading 44 s) | 2.14 GB |
| Lean Ember, + zero-copy reader and scratch maps | accept | **211.2 s** (checking 176 s, reading 17 s) | 2.22 GB |

The store-rollback build (lower memory) has not yet been measured on `init` on this machine.

**Build 480357f on a second machine** (with store rollback and the Nat
primitive checks): native Linux, Intel i7-8750H (6 cores, 12 threads), 15 GB RAM. Single
runs, one after the other, with nothing else heavy running; peak RSS in MiB.

| Checker | Verdict | Wall | Peak RSS |
| --- | --- | ---: | ---: |
| official `leanchecker` v4.36.0 | accept | 68.7 s | 598 MiB |
| Lean Ember 480357f | accept | 84.0 s (checking 78.5 s, reading 5.6 s) | 1006 MiB |

Here Lean Ember takes 1.22× the official time. That ratio cannot be compared with the 0.90× of
the table above: the official checker ran 3.4× faster on this machine but Lean Ember only 2.5×
faster, and these single runs cannot tell whether WSL 2 penalised the official checker more or
Lean Ember has slowed down since. Reading is under 7% of the run, so the time is in checking.
Peak memory is 1006 MiB (1.05 GB), against 2.2 GB in the last measurement above. The official
checker's peak is close on both machines: 610 MB there (unit as recorded), 598 MiB (627 MB)
here.

**Build 46ea711 on the second machine**, with the O(1) per-declaration cache reset (#16), hash
tags in the expression table (#17) and streaming input (#18). Three runs of `scripts/bench.sh`
per checker, alternating, with a browser running; the table shows the fastest run of each
(peak RSS from that run; it varied by under 0.5%). The first Lean Ember run was the slowest,
90.2 s, probably on a cold page cache; the medians are 52.8 s (Lean Ember) and 66.5 s (official),
0.79×.

| Checker | Verdict | Wall | Peak RSS |
| --- | --- | ---: | ---: |
| official `leanchecker` v4.36.0 | accept | 65.6 s | 601 MiB |
| Lean Ember 46ea711 | accept | **51.3 s** | **394 MiB** |

Lean Ember now takes 0.78× the official time and 0.66× its peak memory, against 1.22× and 1.68×
for 480357f above (single runs on an idle machine; the official time is close in both, 68.7 s
and 65.6 s).

## Large test: `std` (Lean core and Std, 101,146 declarations, 584 MB, 10.6 M lines)

Second machine only (the i7-8750H of the second `init` table). The first table uses the same
binary from commit 480357f as that run. The export was built with `scripts/fetch-large.sh std`.
In that table, single runs, one after the other; peak RSS in MiB.

| Checker | Verdict | Wall | Peak RSS |
| --- | --- | ---: | ---: |
| official `leanchecker` v4.36.0 | accept | 111.3 s | 951 MiB |
| Lean Ember 480357f | accept | 145.8 s (checking 136.4 s, reading 9.3 s) | 1886 MiB |

Lean Ember accepts all 101,146 declarations, as the official checker does. It takes 1.31× the
official time (1.22× on `init` on this machine) and 1.98× its peak memory (1.68× on
`init`). As on `init`, reading is under 7% of the run.

**Build 46ea711**, measured as the 46ea711 `init` table above (fastest of three alternating
runs; the slower runs were up to 1.12× slower for Lean Ember and 1.11× for the official checker,
and the medians are 86.9 s and 124.9 s, 0.70×):

| Checker | Verdict | Wall | Peak RSS |
| --- | --- | ---: | ---: |
| official `leanchecker` v4.36.0 | accept | 112.4 s | 948 MiB |
| Lean Ember 46ea711 | accept | **86.8 s** | **726 MiB** |

Lean Ember takes 0.77× the official time and 0.77× its peak memory, against 1.31× and 1.98× for
480357f.

## Large test: `cslib` (401,985 declarations, 2.50 GB, 44.05 M records)

Built with `scripts/fetch-large.sh cslib` using Lean 4.36.0 and
[the Arena's pinned CSLib revision](https://github.com/leanprover/lean-kernel-arena/blob/0702640f/tests/cslib.yaml).
The export contained 44,051,112 records, matching the count reported in
[the Arena run](https://arena.lean-lang.org/run/con-ron-stream/cslib/).

| Checker | Machine | Verdict | Wall | Peak RSS |
| --- | --- | --- | ---: | ---: |
| Lean Ember `a25b34d` (Mojo 1.2.0) | WSL 2 Ubuntu 24.04 | accept | 75.0 min | 2.63 GiB |

In this single run, the checker reported 67.4 minutes for checking declarations and
4.5 minutes for reading the export.

## Hosted Linux benchmarks

### Build `5f92113`

Lean Ember `5f92113` (Mojo 1.2.0) and the official Lean 4.36.0 checker ran sequentially
on the same GitHub-hosted Ubuntu 22.04 VM for each export. The exports used the pinned
Lean toolchain and the recorded Arena time limits. [Validation run](https://github.com/itsalissonsilva/lean-ember/actions/runs/49792395720)

| Export | Arena time limit | Lean Ember wall | Lean wall | Lean Ember peak RSS | Lean peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| `init` | 370 s | 47.67 s | 72.19 s | 375.3 MiB | 605.6 MiB |
| `std` | 600 s | 70.75 s | 96.52 s | 709.6 MiB | 958.3 MiB |
| `cslib` | 1,600 s | 462.84 s | 686.63 s | 2,697.3 MiB | 3,601.3 MiB |

Both checkers accepted all three exports. Init and CSLib ran on AMD EPYC 7763 VMs
and Std ran on an AMD EPYC 9V74 VM. The CSLib export contained 44,051,112 records,
and Lean Ember accepted all 401,985 declarations.

### Build `e556fd4`

This build uses Mojo 1.2.0 and adds native Nat references for Lean 4.34.1. The benchmarks
used Lean 4.36.0 exports and the same paired Ubuntu 22.04 setup, with one run per checker
and export. The Init pair ran on an Intel Xeon Platinum 8573C VM. Std and CSLib ran on
AMD EPYC 7763 VMs. [Validation run](https://github.com/itsalissonsilva/lean-ember/actions/runs/50048170292)

| Export | Arena time limit | Lean Ember wall | Lean wall | Lean Ember peak RSS | Lean peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| `init` | 370 s | 33.69 s | 56.27 s | 377.5 MiB | 607.7 MiB |
| `std` | 600 s | 75.46 s | 113.57 s | 708.0 MiB | 956.8 MiB |
| `cslib` | 1,600 s | 463.24 s | 649.89 s | 2,697.5 MiB | 3,602.2 MiB |

Both checkers accepted all three exports, and Lean Ember checked all 401,985 CSLib declarations.

In a separate WSL 2 run, the same candidate accepted all 58,170 declarations in the
full Lean 4.34.1 `Init` export. It took 414.77 s and used 362.2 MiB peak RSS.

### Build `ef7a701` (Mojo 1.3.0)

For each export, Lean Ember `ef7a701` (Mojo 1.3.0) and the official Lean 4.36.0 checker
ran once, sequentially, on the same GitHub-hosted Ubuntu 22.04 VM. Both checkers accepted
the full `Init`, `Std`, and CSLib exports within the Arena time limits. The Arena’s Nix
shell also built the checker and passed accept and reject smoke tests. [Validation run](https://github.com/itsalissonsilva/lean-ember/actions/runs/50291749339)

| Export | Arena time limit | Lean Ember wall | Lean wall | Lean Ember peak RSS | Lean peak RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| `init` | 370 s | 41.84 s | 66.55 s | 378.8 MiB | 605.9 MiB |
| `std` | 600 s | 66.77 s | 98.10 s | 711.6 MiB | 954.7 MiB |
| `cslib` | 1,600 s | 419.73 s | 634.69 s | 2,701.1 MiB | 3,599.0 MiB |

The Mojo 1.3.0 jobs used AMD EPYC 7763 for `Init`, AMD EPYC 9V74 for `Std`, and Intel Xeon
Platinum 8573C for CSLib. The Mojo 1.2.0 jobs for `e556fd4` used a different CPU model for each
corresponding export, so both the compiler version and the CPU vary across those comparisons.
Manuel’s [same-machine benchmarks](https://github.com/itsalissonsilva/lean-ember/pull/29) compare
the two builds on `Init` and `Std`.

## Optimization history (same files, single runs)

| Change | `grind-ring-5` (10 MB) | `init-prelude` (3.6 MB) |
| --- | ---: | ---: |
| First correct build | 24.9 s | 2.69 s |
| Flat `UInt32`/`UInt64` hash maps instead of `Dict` | 6.1 s (idle machine) | 0.61 s |
| Zero-copy JSON, direct record decoder, scratch maps for traversals | 6.4 s | 0.31 s |
| Store rollback after each declaration | (store: 2.96 M → much smaller) | store 324 k → 66 k nodes |

Official kernel on the Arena runner for comparison: `grind-ring-5` 13.1 G instructions,
`init-prelude` 380 ms.
