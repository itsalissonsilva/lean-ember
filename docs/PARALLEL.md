# Checking declarations in parallel: design proposal

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

Status: phases 1 and 2 done. Work happens on the `parallel` branch, one PR per phase.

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
   (728 MB both) are within noise. The recursion depth limit moves to phase 4: with one
   thread, nothing is checked after an unchecked failure except by the reader, under the
   step bound.
2. **Store accessors.** Outside `store.mojo` and `kernel.mojo`, expression kinds and flags,
   level kinds and parameter flags, level lists, Nat and String literals and the local
   context are read through methods (`exprs.k`, `exprs.flg`, `exprs.has_loose`,
   `levels.k`, `levels.has_param`, `lls.has_param`, `nat_at`, `nat_eq`, `nat_is_zero`,
   `str_at`, `fvar_type`, `fvar_value`), and the loader marks and rolls back the local
   context and temporaries through methods too (`lc_size`, `lc_truncate`, `temp_mark`).
   No behavior change: `std` runs 197.4G instructions against 199.1G (the expression
   accessors skip bounds checks, which the `-D ASSERT=all` build still makes), with cycles
   and peak RSS within noise.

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

## Threads in Mojo 1.3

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
- Built binaries link `libAsyncRTMojoBindings.so` and the other runtime libraries from the
  environment, as they already link `libKGENCompilerRTShared.so`.

## Design

### Two stages

1. **Reading**, on one thread: parse the export; intern names, levels and expressions; run
   the cheap per-declaration checks that guard the environment (name and
   universe-parameter checks, `check_name`), so a duplicate never enters it; add every
   declaration to the environment as soon as its line is read (later declarations need
   types for lookups and values for unfolding); and check inductive and quotient
   declarations on the spot, since they derive recursors that later declarations use.
   Definitions, theorems and opaque declarations become tasks.
2. **Checking**, on N workers: each takes the next task from an atomic counter. The stores
   are not written by the reader while workers run; every entry of `env.consts` that
   inductive checking edits after `add` is final before the first worker starts.

### Same verdict as the streaming checker

Today the verdict is the first failure while streaming, or, if there is none, the first
failing unsafe or partial body, which `finish` checks at the end. The new order is the
same: failures are ordered by (stage, line). Stage 1 holds the reader's own failures
(malformed records, unsupported formats, name checks, inductive errors), safe
declarations, and the headers of unsafe and partial definitions (`check_type_header` and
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
  failure, in (stage, line) order, has finished; one thread then prints it and exits the
  process without waiting for the others. A recursion depth limit declines; it counts
  every recursive path (`infer`, `whnf_core`, `is_def_eq`, level instantiation and
  normalization, the store's instantiate, lift, lower and abstract functions, the NbE
  modules), and it is set above the deepest recursion that any accepted test, `init`,
  `std` and the Mathlib prefix need, which phase 1 measures. The reader checks inductives
  with a much lower soft fuel bound: when it is reached, the tasks before the reader's
  position are checked first, and if none fails the reader resumes with the full fuel.

Stage-2 tasks (unsafe and partial values) use the end of the file as their position, for
the limit and for every flag, which is exactly what `finish` sees today: the full
environment, `nat_validated` and `quot_init` as the last declaration left them, and every
native Nat operation (with no stage-1 failure, all of their checks passed).

### Shared store and per-worker state

Reading builds the stores; once it ends they are frozen and shared, and each worker has
its own overlay on top of each of them. Today only the expression store and the local
context are truncated after a declaration; levels, level lists and the Nat and String
literal tables keep growing during checking. So each table has its own base size:

- Ids below a table's base size refer to the shared arrays; ids from it up refer to the
  worker's own arrays, which every worker numbers from the same base. This holds for the
  local context too, for reads as well as new ids: free-variable ids start at its base
  length, which keeps the free variables inductive checks created (their expressions are
  kept, and the base is frozen after the last inductive, so their ids stay valid).
- `intern` looks up the shared hash table (read only, no locking), then the worker's own.
- The names table gets no overlay: checking does not create names, which phase 3 enforces
  by making it part of the immutable shared reference.
- Overlays are emptied after each declaration.
- Per worker: the caches that are reset per declaration (`infer`, `whnf`, `whnf_core`,
  unfolding, `eqv`, failure, level instantiation, the NbE value store) and also state that
  lives inside the stores today: `LevelStore.norm_cache`, which is never reset, the
  `ExprStore` memo tables and scratch space for instantiation, lifting, lowering and
  abstraction, and the work counters.

The shared part is passed as an immutable reference, so the compiler rejects any write to
it during checking. Before phase 2 the code read store columns directly in about 110
places (`k.exprs.kind[Int(e)]` and similar), plus about 10 reads of level, level-list, Nat
and String columns; phase 2 put them behind methods like the `ga`, `gb` and `gc`
accessors. In phase 3 those methods and the store internals (`intern`, `instantiate`,
`abstract`) pick the shared or the overlay array, at the cost of one comparison per access.

`Kernel` becomes the per-worker state (overlays, local context, caches, counters) with a
reference to the shared part (environment, base stores, well-known names and ids, the
position-indexed flags). The final line keeps the same fields; "checking" becomes the wall
time of the checking stage, and the expression count is the shared store's.

## Phases

Each phase is one PR to `parallel`, with CI green and verdicts identical on the Arena
suite, the extra tests, `init` and `std`.

1. **Position-indexed state and the two-stage driver**, single-threaded: read everything,
   then check the tasks in file order. `Env.find` with a limit; flags with positions; name
   checks on the reader; failures ordered by (stage, line). Check time and peak RSS within
   2% of `main`. Done; see Progress.
2. **Store accessors**: every column read goes through a method; no behavior change. Check
   time within 2% of `main`. Done; see Progress.
3. **Overlays**, still single-threaded: freeze the base after reading, intern into a
   per-task overlay, empty it per declaration, move the store-internal caches to the
   worker. Check time within 2% of `main` (`intern` now probes two tables for a new node).
4. **Workers**: depend on `max-core`; `--jobs N` (default 1 until the Arena question below
   is settled); one `Kernel` per worker; atomic task counter; early stop after the first
   failure; a recursion depth limit, calibrated on the deepest recursion the accepted
   tests, `init`, `std` and the Mathlib prefix reach; counters summed for `--stats`. CI runs the suite with `--jobs 1` and `--jobs
   4` and compares verdicts. Benchmark `init` and `std` at 1, 2, 4, 8 and 12 threads, with
   peak RSS.
5. **Optional**: overlap reading with checking (stable chunked arrays instead of growing
   lists, so workers can read while the reader appends), and parallel parsing.

GPU work follows on a machine with an NVIDIA GPU, starting from the GPU items in the
roadmap, on top of the shared, read-only store that phase 3 builds.

## Risks

- **Overlay overhead** on the single-threaded path. Measured in phase 2; the plan stops if
  the accessors cost more than 2% and cannot be made cheaper.
- **Memory** grows with workers: each has its own caches and overlay. Measured in phase 4;
  `--jobs` lets a run trade speed for memory.
- **Hidden shared mutable state**: any write to shared data during checking is a data
  race. Phase 3 passes the shared part as an immutable reference, so such writes fail to
  compile before any worker exists.
- **Overlapping reading with checking** (phase 5) would let workers see entries of
  `env.consts` that inductive checking still edits; it needs its own design.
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
