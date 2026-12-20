# Checking declarations in parallel: design proposal

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

Status: proposal. Work happens on the `parallel` branch, one PR per phase.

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

No declaration takes more than 1.5% of the time, so up to about 30 threads the critical
path is not the limit: the bound is the work divided by the threads, plus reading. With 12
threads that is about 4.7 + 29.7 / 12 ≈ 7 s for `init` instead of 34 s. Inductive
declarations are rare and cheap, so they can stay on the reading thread.

Declaration-level parallelism is also the groundwork for GPU work: it needs the same split
between a shared, read-only store and per-task state.

## Threads in Mojo 1.3

The `mojo` package ships only the standard library, which has `Atomic` but no threads and no
`parallelize`. `parallelize` is in MAX: `from max.algorithm import parallelize`, from the
`max-core` package (which also pulls `max-mojo-libs`, `max-shmem-libs` and the compiler).
Measured on the development machine (12 logical CPUs):

- A synthetic job of 48 equal tasks, with workers taking the next task from an atomic
  counter: about 4,300 ms sequentially and 447 to 493 ms with 12 workers (8.7× to 9.6×, three
  runs).
- The project environment grows from 312 MB (`mojo`) to 478 MB (`mojo` and `max-core`
  26.8.0). The full `modular` package is 1.3 GB and is not needed.
- Worker threads get the stack limit of the process: with `ulimit -s unlimited`, as the
  Arena runs the checker, a worker recursed 2 million frames, like the main thread; with
  8 MB both overflow at the same depth.
- Built binaries link `libAsyncRTMojoBindings.so` and the other runtime libraries from the
  environment, as they already link `libKGENCompilerRTShared.so`.

## Design

### Two stages

1. **Reading**, on one thread: parse the export, intern names, levels and expressions, add
   every declaration to the environment as soon as its line is read (types and values are
   needed by later declarations for lookups and unfolding), and check inductive and
   quotient declarations on the spot, since they derive recursors that later declarations
   use. Definitions, theorems and opaque declarations become tasks.
2. **Checking**, on N workers: each takes the next task from an atomic counter and checks
   it against the environment preceding it. The stores are not written by the reader while
   workers run.

The verdict is the first failure in file order, as today: rejections, declines and errors
from either stage are recorded with their line, and the earliest one is reported. A
worker skips tasks after the earliest failure found so far.

Checking a declaration against an environment that already holds later declarations, and
before earlier bodies are checked, gives the same verdicts if two conditions hold:

- **A check sees only its prefix.** `Env.find` takes the task's environment size as a limit,
  so a reference to a later constant is still "unknown constant".
- **Global state is read at the task's position.** State the reader changes as it goes is
  recorded with the position where it changed, and a check compares that position with its
  own: `nat_validated`, `quot_init`, `lean_438_rules`, `native_nat_ops` (per operation) and
  the Nat and String reference data. Today these flags are read at the moment of the check;
  with deferred checking they would otherwise be read at the end of the file.

An earlier definition that is ill-typed does not change the verdict: its own task fails,
and it comes first in file order, whatever a later check did with its body. Unsafe and
partial definitions are already checked after everything else (`finish`); they become tasks
too.

### Shared store and per-task overlays

Checking creates expressions, levels, level lists, Nat and String literals and free
variables: every `instantiate`, `whnf` result and literal operation interns new nodes, and
today the loader truncates the expression store and local context after each declaration.
With parallel workers the stores built by reading become a frozen, shared base, and each
worker gets an overlay:

- Ids below the base size refer to the shared arrays; ids from the base size up refer to the
  worker's own arrays. Each worker numbers its own nodes from the same base size.
- `intern` looks up the shared hash table (read only, no locking) and then the worker's own.
- An overlay is emptied after each declaration, as the store is truncated today.
- Caches (`infer`, `whnf`, `eqv`, failure, level instantiation, the NbE value store) are
  already per declaration; they become per worker.

The code reads store columns directly (`k.exprs.kind[Int(e)]` and similar, more than 200 sites
in `tc.mojo`, `inductive.mojo`, `kernel.mojo` and the NbE modules). These go through
accessors that pick the shared or the overlay array, which costs one comparison per access
on the single-threaded path; a phase below measures it before any thread exists.

`Kernel` becomes the per-worker state (overlays, local context, caches, counters) with a
reference to the shared part (environment, base stores, well-known names and ids, the
position-indexed flags).

## Phases

Each phase is one PR to `parallel`, with CI green and verdicts identical on the Arena
suite, the extra tests, `init` and `std`.

1. **Position-indexed state and the two-stage driver**, single-threaded: read everything,
   then check the tasks in file order. `Env.find` with a limit; flags with positions.
   Check time and peak RSS within 2% of `main`.
2. **Store accessors**: every column read goes through a method; no behavior change. Check
   time within 2% of `main`.
3. **Overlays**, still single-threaded: freeze the base after reading, intern into a
   per-task overlay, empty it per declaration.
4. **Workers**: depend on `max-core`; `--jobs N` (default 1 until the Arena question below is
   settled); one `Kernel` per worker; atomic task counter; early stop after the first
   failure; counters summed for `--stats`. CI runs the suite with `--jobs 1` and
   `--jobs 4` and compares verdicts. Benchmark `init` and `std` at 1, 2, 4, 8 and 12
   threads, with peak RSS.
5. **Optional**: overlap reading with checking (stable chunked arrays instead of growing
   lists, so workers can read while the reader appends), and parallel parsing.

GPU work follows on a machine with an NVIDIA GPU, starting from the GPU items in the
roadmap, on top of the shared, read-only store that phase 3 builds.

## Risks

- **Overlay overhead** on the single-threaded path. Measured in phase 2; the plan stops if
  the accessors cost more than 2% and cannot be made cheaper.
- **Memory** grows with workers: each has its own caches and overlay. Measured in phase 4;
  `--jobs` lets a run trade speed for memory.
- **Hidden shared mutable state**: any write to shared data during checking is a data race.
  Phase 3 makes the base read-only before workers exist, so writes show up as failures in
  single-threaded runs first.
- **Dependency**: `max-core` must be installable wherever the checker is built (CI and the
  Arena build script). Its version is tied to the Mojo version.

## Open questions

- Does the Arena allow several threads, and does it measure wall time? The checker should
  default to one thread there until this is known.
- How many threads does the CI runner have, and should the extra tests run in parallel?

## References

- [AnTT parallelism notes](https://github.com/anthropics/rattle/blob/main/antt/docs/parallelism.md):
  declaration-level tasks on a work-stealing pool, a shared append-only term arena with
  per-task memo tables and scratch space.
- [docs/NBE.md](NBE.md): the NbE value store, which is per declaration and so per worker.
