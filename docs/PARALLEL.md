# Checking declarations in parallel

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

Status: done. Each phase was one PR to the `parallel` branch, merged into `main` in #60.

## Progress

1. **Two-stage driver** (single-threaded). Definitions, theorems, opaques and axioms are
   queued as tasks when read and added to the environment; a task records its index and the
   flags at its line, and is checked with `Env.find` limited to the constants before it. A
   native Nat operation reduces only for tasks after its definition. The reader still checks
   names, inductives and quotients. The queue is checked every 64 tasks (`-D TASK_BATCH`),
   while their expressions are in cache: checking all of them after reading cost 8% more
   cycles and 50 MB on `std`. A failure while reading comes after the queued tasks, which
   are checked first. Inductives and quotients read while tasks wait have a bound of 4,096
   reduction steps (`-D SOFT_STEPS`), which also bounds the recursion depth, so a
   non-terminating body before an inductive cannot exhaust the stack. Native Nat operations
   charge their work in 64-bit limbs and String literal expansion one step per 8 bytes, so
   one step cannot take long either. Past the bound the inductive is rolled back, the
   waiting tasks are checked, and the inductive runs again without the bound; no inductive
   in `init` or `std` reaches it (the `--stats` of a `-D STATS` build counts rollbacks).
   CI's checked build defers every task to the end and sets
   the bound to 16, so some inductives roll back. Verdicts and messages match `main` on all
   274 test files. On `init` and `std` instructions are 0.7% above `main` (`std`: 199.1G
   against 197.8G), while cycles (146.5G to 148.4G against 148.0G to 151.6G) and peak RSS
   (728 MB both) are within noise. A recursion depth limit was left for later (with one
   thread, nothing is checked after an unchecked failure except by the reader, under the
   step bound); worker processes made it unnecessary (phase 3).
2. **Store accessors.** Outside `store.mojo` and `kernel.mojo`, expression kinds and flags,
   level kinds and parameter flags, level lists, Nat and String literals and the local
   context are read through methods (`exprs.k`, `exprs.flg`, `exprs.has_loose`,
   `levels.k`, `levels.has_param`, `lls.has_param`, `nat_at`, `nat_eq`, `nat_is_zero`,
   `str_at`, `fvar_type`, `fvar_value`), and the loader marks and rolls back the local
   context and temporaries through methods too (`lc_size`, `lc_truncate`, `temp_mark`).
   No behavior change: `std` runs 197.4G instructions against 199.1G (the expression
   accessors skip bounds checks, which the `-D ASSERT=all` build still makes), with cycles
   and peak RSS within noise.
3. **Worker processes.** `--jobs N` (default 1) checks the queue in N worker processes,
   started with `fork`: each inherits the reader's stores and environment copy on write, so
   the checking code is unchanged and a run with one job is the same as before (`std`:
   197.43G instructions both). Workers claim queued declarations in file order from a
   counter in shared memory; the first failure in file order is the verdict, final once
   every declaration before it is checked, and the workers still running are then killed. A
   worker that dies fails the declaration it was checking. In this phase the queue was
   checked with workers at the end of the export, or when an inductive reached the reader's
   step bound (phase 4 starts them while reading). Checking `std` takes 34.6 s with one job
   and 12.7, 10.2 and 9.2 s with 4, 6 and 12 (6 cores, 12 threads); the run takes 40 s,
   18.6, 16.1 and 15.0 s, of which reading is 5.9 s. A worker hash-conses its new
   expressions in a table of its own and starts its per-declaration caches afresh
   (`Kernel.freeze`), since writing the inherited ones would copy them: the peak memory of
   the run (proportional set size of all processes) is 1.0 GB with 4 workers and 1.1 GB
   with 12, against 0.72 GB with one job, and was 1.9 and 4.0 GB before. CI runs the suite
   and the extra tests with `--jobs 4` and compares every verdict and diagnostic.

   Per-worker overlays on a shared store, the plan for threads, were built first and
   measured: every store access chooses between the base and the overlay, and interning
   probes two tables, which cost 16% more cycles on `init` with no worker at all (5% from
   the accessors alone). Processes need neither.
4. **Reading while workers check.** Workers start on the declarations queued so far while
   the reader goes on (`_overlap`), once the previous batch is done and at least 2,048
   declarations (`-D PAR_BATCH`) and a quarter of those given to workers so far wait. Once
   a declaration of a batch fails, the reader stops after the declaration it is reading,
   waits until the failure is final, and reports it: the declarations after it in the file
   come later. End-to-end times (6
   cores, 12 threads; phase 3 in brackets):

   | Jobs | `init` | `std` |
   | ---: | ---: | ---: |
   | 1 | 22.0 s (21.8) | 38.8 s (41.6) |
   | 2 | 10.8 s (14.0) | 19.6 s (26.0) |
   | 4 | 6.5 s (10.0) | 11.3 s (17.8) |
   | 6 | 7.2 s (8.4) | 11.9 s (15.3) |
   | 12 | 6.9 s (7.5) | 12.7 s (14.9) |

   The one-job row runs the same code in both; back-to-back runs on this laptop vary by up
   to 7%. Reading `std` alone takes 5.4 s; it takes 7.3 s alongside 4 workers and 9.5 to 10.2 s
   alongside 6 or 12, which share its caches and memory bandwidth: this laptop is fastest
   with 4. The peak memory (proportional set size of all processes) is 1.05 to 1.3 GB with
   2 to 12 workers, against 0.72 GB with one job. Batches grow because every start copies
   the reader's page tables, and each page the reader writes afterwards is copied again:
   with batches of a fixed 2,048 declarations, the reader took 1.6 million page faults with
   12 workers, against 220,000 to 490,000 with growing batches. Lowering the workers'
   priority (`nice` 10) changed nothing, and starting at most 3 or 4 workers while reading
   (all of them for the rest) gained about 1 s with 12 jobs, within the noise of
   back-to-back runs, so neither was kept. CI's checked build starts workers on as few as
   64 declarations, so the suite starts them many times while reading.

## Why

The checker reads an export and checks each declaration when its line is reached, on one
thread. Timing every declaration of `init` and `std` (an instrumented build, one run each)
shows how much parallel work there is:

| | `init` | `std` |
| --- | --- | --- |
| Declarations | 58,547 | 101,146 |
| Check time | 29.7 s | 50.6 s |
| Slowest declaration | 0.41 s (1.4%) | 0.77 s (1.5%) |
| Slowest 1% of declarations | 34% of the time | 35% |
| Slowest 10% | 81% | 75% |
| Inductive and quotient declarations | 0.2% of the time | 0.2% |
| Reading (parsing and interning), sequential | 4.7 s | 8.2 s |

No declaration takes more than 1.5% of the time, so up to about 30 threads the longest
declaration is not the limit: the bound is the work divided by the threads, plus reading.
Scaling is not linear (the synthetic test below gives about 9× on 12 workers), so 12
threads would take `init` from 34 s to about 8 s. Inductive declarations are rare and
cheap, so they can stay on the reading thread.

## Threads or processes

The checker uses processes (Progress, item 3). What was measured for threads:

The `mojo` package ships only the standard library, which has `Atomic` but no threads and
no `parallelize`. `parallelize` is in MAX: `from max.algorithm import parallelize`, from
the `max-core` package (which also pulls `max-mojo-libs`, `max-shmem-libs` and the
compiler). Measured on the development machine (12 logical CPUs):

- A synthetic job of 48 equal tasks, with workers taking the next task from an atomic
  counter: about 4,300 ms sequentially and 447 to 493 ms with 12 workers (8.7× to 9.6×,
  three runs).
- The project environment grows from 312 MB (`mojo`) to 478 MB (`mojo` and `max-core`
  26.8.0). The full `modular` package is 1.3 GB and is not needed.
- Worker threads get the stack limit of the process: with `ulimit -s unlimited`, as the
  Arena runs the checker, a worker recursed 2 million frames, like the main thread; with 8
  MB both overflow at the same depth.
- Threads made with `pthread_create` through `external_call` (no MAX) do not: with the
  default attributes a thread overflowed below a million frames even with `ulimit -s
  unlimited`, and with a 4 GB stack (`pthread_attr_setstacksize`) it recursed 10 million.
- Built binaries link `libAsyncRTMojoBindings.so` and the other runtime libraries from the
  environment, as they already link `libKGENCompilerRTShared.so`.

The same synthetic job with 12 `fork`ed processes and the counter in shared memory took 398
ms. Processes need no new dependency, keep the checking code and its single-job cost as
they are, and isolate a worker that overflows its stack. Threads would share the stores and
caches, which the checker writes on every check: the overlays that keep them apart cost 16%
of cycles with no worker (Progress, item 3). A thread that does not terminate cannot be
killed either, only asked to stop from the reduction loop. What threads would save is the
`fork` and the pages the reader copies after it (Progress, item 4).

## Design

### Two stages

1. **Reading**, on one thread: parse the export; intern names, levels and expressions; run
   the cheap per-declaration checks that guard the environment (name and
   universe-parameter checks, `check_name`), so a duplicate never enters it; add every
   declaration to the environment as soon as its line is read (later declarations need
   types for lookups and values for unfolding); and check inductive and quotient
   declarations on the spot, since they derive recursors that later declarations use.
   Definitions, theorems and opaque declarations become tasks.
2. **Checking**, in N worker processes: each takes the next task from a counter in shared
   memory. The reader goes on while workers run; a worker sees the stores and environment
   as they were when it was forked, so entries of `env.consts` that inductive checking
   edits later are not seen, and every one it needs (those before its tasks) is final.

### Same verdict as the streaming checker

Today the verdict is the first failure while streaming, or, if there is none, the first
failing unsafe or partial body, which `finish` checks at the end. The new order is the
same: failures are ordered by (stage, line). Stage 1 holds the reader's own failures
(malformed records, unsupported formats, name checks, inductive errors), safe
declarations, and the headers of unsafe and partial definitions (`check_header_type` and
the primitive checks, which run while streaming today); stage 2 holds only the values of
unsafe and partial definitions. Each failure records its kind (rejection, decline or
internal error, exit 1, 2 or 3), its line and its subject, which are what the final
message prints today.

A stage-1 task, checked after the whole file is read against an environment that already
holds later declarations and unchecked earlier bodies, gets the same verdict as today if:

- **It sees only its prefix.** `Env.find` takes a limit, the declaration's own index
  (exclusive), so `def f : Nat := f` still finds no `f`, and a reference to a later
  constant is still "unknown constant"; an unsafe definition's type that mentions a later
  constant is still rejected.
- **It reads changing state at its own position.** `nat_validated` and `quot_init` are set
  by the reader at some line; they are recorded with that position, and a task compares it
  with its own. `native_nat_ops` is decided on the reader (`matches_any` against the
  reference) but takes effect only after the operation's own check today, so it is
  recorded with the operation's position and applies to strictly later tasks, as now.
  `lean_438_rules` needs no position: the export metadata must precede every declaration.
  The String literal check reads `env.contains(Char.ofNat)` and
  `env.contains(String.ofList)`, which the limit already covers. The NbE modules read the
  same flags.
- **An earlier failure cannot keep it from finishing.** Today an ill-typed body is never
  unfolded, because the run stops at its failure; now later checks may unfold it. A
  non-terminating body can then exhaust the fuel (2^30 steps, in practice a timeout) or
  the stack (`ulimit -s unlimited` turns deep recursion into running out of memory). Three
  rules handle this. The verdict is final as soon as every task before the earliest
  failure, in (stage, line) order, has finished; the workers still running are then
  killed. A worker that dies, from a stack overflow or otherwise, fails only the task it
  was checking, which is the verdict only if no task before it fails. (With threads, one
  overflow would end the whole run, so the plan had a recursion depth limit; processes
  make it unnecessary.) The reader checks inductives with a much lower soft fuel bound:
  when it is reached, the tasks before the reader's position are checked first, and if
  none fails the reader resumes with the full fuel.

Stage-2 tasks (unsafe and partial values) use the end of the file as their position, for
the limit and for every flag, which is exactly what `finish` sees today: the full
environment, `nat_validated` and `quot_init` as the last declaration left them, and every
native Nat operation (with no stage-1 failure, all of their checks passed).

### Worker processes

A worker is a `fork` of the checker made when a batch of the queue is started (`procs.mojo`,
`_launch` and `_collect` in `loader.mojo`). It shares every page with the reader until it writes
one, so it reads the stores, the environment and the position-indexed flags as the reader
left them, with no locking and no change to the checking code. One anonymous shared
mapping holds the next task to claim, the first failed task, each worker's current task,
failure message and work counters (summed for `--stats`), and one byte per task set once it
is checked. The reader looks at it after each declaration it reads, to collect a finished
or failed batch; collecting polls it to stop the workers early once a failure is final, and
reaps them; a worker is
killed when the parent exits (`PR_SET_PDEATHSIG`), so a run stopped by a timeout leaves
none behind. Linux only.

What a worker writes is copied page by page, so a worker writes as little inherited memory
as it can: `Kernel.freeze` keeps the expression table read only (new expressions are
hash-consed in a table of the worker's own, probed first) and replaces the per-declaration
caches and traversal memos with empty ones. The columns of the stores only grow at their
end; the smaller tables (levels, Nat and String literals, the closed-type cache) are written
as before and copied when they are.

A failure message longer than 64 KiB is not passed back: the parent checks that declaration
again itself, which gives the same message. The counts of workers stopped early are not in
`--stats`, which is printed only when the export is accepted. The process has the Mojo
runtime's threads as well as the main one; a worker is a copy of the main thread only, and
uses nothing from the runtime but memory allocation, which `fork` keeps working.

## Phases

Each phase was one PR to `parallel`, with CI green and verdicts identical on the Arena
suite, the extra tests, `init` and `std`.

1. **Position-indexed state and the two-stage driver**, single-threaded: read everything,
   then check the tasks in file order. `Env.find` with a limit; flags with positions; name
   checks on the reader; failures ordered by (stage, line). Check time and peak RSS within
   2% of `main`. Done; see Progress.
2. **Store accessors**: every column read goes through a method; no behavior change. Check
   time within 2% of `main`. Done; see Progress. (Overlays, which these accessors were for,
   were dropped in phase 3.)
3. **Worker processes**: `--jobs N`, early stop after the first failure, CI comparing the
   suite with and without workers. Done; see Progress.
4. **Overlap reading with checking**: start workers on the declarations read so far while
   the reader goes on, since reading is now a third of the run with 12 workers. Benchmark
   `init` and `std` at 1, 2, 4, 6 and 12 jobs, with peak memory. Done; see Progress.

GPU work follows on a machine with an NVIDIA GPU, starting from the GPU items in the
roadmap.

## Risks

- **Memory** grows with workers: each has its own caches and new expressions, and copies
  the pages it writes. Measured in phase 3; `--jobs` lets a run trade speed for memory.
- **Overlapping reading with checking** (phase 4): workers see a snapshot taken when they
  are forked, so entries of `env.consts` that inductive checking edits later are never
  seen half done; tasks only use constants before them, all read before the fork.
- **More workers than the memory system feeds**: past 4 jobs on a 6-core laptop the
  reader slows down more than the workers gain. The best `--jobs` depends on the machine.
- **Portability**: workers use `fork`, `mmap`, `prctl` and `waitpid`, so `--jobs` above 1
  needs Linux (as CI and the Arena use).

## The Arena

The [Arena](https://arena.lean-lang.org/) ranks checkers by soundness and completeness
first, then by the time of the `mathlib` test: a virtual CPU time computed from instruction
counts (6.0 G instructions per second), which, it notes, "does not reflect parallel
processing capabilities that some checkers may use". Wall time is recorded, not ranked.
Several processes are not forbidden (checkers run unsandboxed), but `perf stat` counts the
user-space instructions of every child process and thread, so workers do not improve the
ranked time and can raise it a little (caches each worker builds again). The timeouts of
the real-world and performance tests are set from the official checker's wall times
([lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena)), and enforced on
wall time, which workers do help with. Checkers run on the `nscloud-ubuntu-22.04-amd64-8x16`
runner (8 vCPU, 16 GB, no GPU requested), per the Arena's
`.github/workflows/build-and-deploy.yml`. So the checker defaults to one job, and `--jobs N`
serves runs where wall time matters.

## References

- [AnTT parallelism notes](https://github.com/anthropics/rattle/blob/main/antt/docs/parallelism.md):
  declaration-level tasks on a work-stealing pool, a shared append-only term arena with
  per-task memo tables and scratch space.
- [docs/NBE.md](NBE.md): the NbE value store, which is per declaration and so per worker.
