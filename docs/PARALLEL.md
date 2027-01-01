# Checking declarations in parallel

[Lean Ember](../README.md) · [Architecture](ARCHITECTURE.md) · [Roadmap](ROADMAP.md)

`--jobs N` checks declarations in N worker processes while the export is read. The verdict
and diagnostic are the same as with one job. It needs Linux; elsewhere `--jobs` above 1 is a
usage error. The default is 1 job (no workers), because the Arena ranks by instruction
count, not wall time (see [The Arena](#the-arena)). Where this page does not say otherwise,
measurements are of the base engine (`--engine base`).

## Reading and checking

The reader parses the export, interns names, levels and expressions, and runs
`check_header_names` (name and universe-parameter checks), so a duplicate never enters the
environment. It adds every declaration to the environment when its line is read. Axioms,
definitions, theorems and opaques are queued as tasks. Inductives and quotients are checked
on the reader, since later declarations use the recursors they derive; they take 0.2% of the
check time.

With one job, the queue is checked every 64 tasks (`-D TASK_BATCH`), while their expressions
are still in cache. Checking all of them after reading cost 8% more cycles and 50 MB on
`std`.

### Same verdict as checking each line when read

The verdict is the first failure in file order. Unsafe and partial values come after all
other failures. A queued task gets the verdict it would get if checked when its line was
read:

- **It sees only the constants before it.** `Env.find` ignores indices from `Env.limit`
  on, which is set to the task's own index. So `def f : Nat := f` finds no `f`, and a
  reference to a later constant is still "unknown constant". The String primitive checks
  use `Env.contains`, so the limit covers them too.
- **It sees the reader's state at its line.** A task records `nat_validated` and
  `quot_init`. A native Nat operation reduces only for tasks after its definition
  (`native_nat_ops` maps it to its index; `Kernel.native_nat_op`). `lean_438_rules` needs no
  position, since the metadata precedes every declaration.
- **Unsafe and partial definitions**: their headers are tasks; their values are checked in
  `finish`, after the queue, against the whole environment and the state at the end of the
  export.
- **A failure while reading** (malformed record, duplicate name, failing inductive) comes
  after the tasks queued before it, so `run` checks those first.

### Bodies that do not terminate

An inductive on the reader, or a later task in a worker, may unfold an earlier body that
fails to check and does not terminate. Two rules keep this from changing the verdict:

- An inductive or quotient read while tasks wait runs with a bound of 4,096 reduction steps
  (`-D SOFT_STEPS`, `_read_bounded`), which also bounds recursion depth. Native Nat
  operations charge their work in 64-bit limbs, and String literal expansion one step per 8
  bytes, so one step stays short. Past the bound the inductive is rolled back, the waiting
  tasks are checked, and the inductive runs again without the bound. No inductive in `init`
  or `std` reaches it (`--stats` of a `-D STATS` build counts rollbacks). While workers check
  a batch, reading does not wait for it, nor counts a rollback, if a forked process first
  accepts the inductive without the bound within 0.5 s (`_ends_alone`). 16 inductives in a
  2.9 GB Mathlib prefix pass the bound, and all end within 0.08 s.
- With workers, the first failure is final once every task before it is checked; the
  workers still running are then killed. A worker that dies (a stack overflow, for
  instance) fails only the task it was checking.

## Worker processes

A worker is a `fork` of the checker (`procs.mojo`; `_launch`, `_worker` and `_collect` in
`loader.mojo`). It inherits the stores and environment copy on write, except one table that it
only reads (see Memory below), so the checking code is unchanged and needs no locking. A run
with one job costs the same as without worker support (`std`: 197.43G instructions both).

A worker sees the reader's state as it was at the `fork`. Entries of `env.consts` that
inductive checking edits later are never seen half done, and every constant a task uses comes
before it, so it was read before the fork.

- **Claiming.** Workers claim tasks in file order, up to 8 at a time, from a counter in one
  anonymous shared mapping. Neighbouring tasks use the same definitions, whose values the
  fast engine then finds in its cache. The mapping also holds the first failed task, each
  worker's current task, failure message and work counters, and one byte per task set once
  it is checked. Its layout is described above `NO_FAILURE` in `loader.mojo`.
- **Overlap.** After each declaration it reads, the reader collects a finished or failed
  batch (`_overlap`). It starts a new batch once none is running and at least 2,048 tasks
  (`-D PAR_BATCH`) and a quarter of all tasks started so far are waiting. Batches grow
  because each start copies the reader's page tables, and every page the reader then writes
  is copied again. With a fixed 2,048, the reader took 1.6 million page faults with 12
  workers, against 220,000 to 490,000 with growing batches.
- **Failure.** Once a task of a batch fails, the reader stops after the declaration it is
  reading, waits until the failure is final, and reports it.
- **Memory.** The reader keeps the hash table of expressions in shared memory
  (`ExprStore.share`), since it writes all over it and would copy most of its pages after every
  start. A worker only reads that table, skipping the expressions made since the `fork`, and uses
  one of its own, probed first, for new ones and those that it enters (`ExprStore.in_table`). It also gets empty
  per-declaration caches and traversal memos, so it copies few pages. The nodes only
  grow at their end; the smaller tables (levels, Nat and String literals, the closed-type
  cache, the variables that `let`s and projections read) are written as before. Without
  `freeze`, peak memory with 4 and 12 workers was 1.9 and 4.0 GB.
- **Cleanup.** A worker is killed when its parent exits (`PR_SET_PDEATHSIG`), so a run
  stopped by a timeout leaves none behind. SIGCHLD is reset to its default, so workers are
  not reaped out of the parent's sight.
- **Long messages.** Messages longer than 64 KiB are not passed back: the parent checks that
  task again, which gives the same message. If the two engines disagree, the message is
  shortened instead, since what the fast engine accepts depends on the worker's session.
- **`--stats`** adds up the workers' counters. Some differ from a run with one job, since
  each worker starts its caches afresh. It is printed only on acceptance, so no worker was
  stopped early.
- **Lost workers.** If no `fork` succeeds, the batch is checked in process; if only some
  start, they share the batch. While reading, dead workers are noticed every 256
  declarations (`reap_ended`). A worker that dies while checking a declaration fails it
  ("worker process killed by signal N while checking this declaration", or "…exited while
  checking…"); an unchecked declaration before the verdict is reported as "a worker process
  ended without checking this declaration".
- **Runtime threads.** The process also has the Mojo runtime's threads. A worker copies only
  the main thread and uses nothing from the runtime except memory allocation, which works
  after `fork`.

## Measurements

End-to-end times of the fast engine on the Lean 4.36.0 exports, best of 3 runs on a 6-core,
12-thread laptop. On a GitHub runner, full Mathlib takes 306 s with one job and 160 s with 4
([results](RESULTS.md#lean-4380-rc1-fast-engine)).

| Jobs | `init` | `std` |
| ---: | ---: | ---: |
| 1 | 9.4 s | 18.0 s |
| 2 | 5.0 s | 8.9 s |
| 4 | 3.4 s | 6.2 s |
| 6 | 3.7 s | 6.4 s |
| 12 | 4.0 s | 6.9 s |

- The fast engine reads `std` in 2.8 to 3.1 s alone, 3.3 to 3.4 s alongside 4 workers and 4.7
  to 5.1 s alongside 6 or 12, which share its caches and memory bandwidth. So this laptop is
  fastest with 4; the best `--jobs` depends on the machine.
- Its peak memory (proportional set size of all processes) is 0.6 GiB on `init` and 0.9 GiB on
  `std` with one job, and up to 1.1 and 1.9 GiB with more. Repeated runs differ by up to 0.3 GiB.
- Starting workers while reading, rather than at the end, took `std` with 4 jobs from
  17.8 s to 11.3 s in the base engine.
- With one job, the queue cost the base engine 0.7% more instructions on `std` than checking
  each line when read (199.1G against 197.8G), with cycles and peak RSS within noise. Store
  accessors that skip bounds checks then brought it to 197.4G.

How much parallel work there is, from one run of the base engine in an older build that times
each declaration, which also slows reading:

| | `init` | `std` |
| --- | --- | --- |
| Declarations | 58,547 | 101,146 |
| Slowest declaration | 1.4% of the check time | 1.5% |
| Slowest 10% of declarations | 81% of the time | 75% |
| Reading (parsing and interning) | 4.7 s | 8.2 s |

No declaration takes more than 1.5% of the time, so up to about 30 workers the slowest
declaration is not the limit; the work per worker is, and with more workers, reading.

## Processes, not threads

Processes need no new dependency, keep the checking code and its one-job cost unchanged,
and confine a stack overflow or a non-terminating check to one worker, which can be killed.
What threads would save is the `fork` and the pages copied after it. Threads:

- Shared stores need per-worker overlays: every access chooses between base and overlay,
  and interning probes two tables. This cost 16% more cycles on `init` with no worker (5%
  from the accessors alone).
- The `mojo` package has `Atomic` but no threads. `parallelize` is in MAX (`max-core`),
  which grows the environment from 312 MB to 478 MB.
- MAX worker threads get the process's stack limit. Threads from `pthread_create` with the
  default attributes overflowed below a million frames even with `ulimit -s unlimited`
  (the Arena's setting); a 4 GB stack (`pthread_attr_setstacksize`) reached 10 million.
- A thread that does not terminate cannot be killed, only asked to stop from the
  reduction loop.
- A synthetic job of 48 equal tasks on 12 logical CPUs: about 4,300 ms sequentially, 447 to
  493 ms with 12 threads, 398 ms with 12 `fork`ed processes.

Also tried and dropped:

- Lowering the workers' priority (`nice` 10) changed nothing.
- Starting at most 3 or 4 workers while reading gained about 1 s with 12 jobs, within noise.
- Decoding the export in another process, ahead of the reader (branch
  [`parallel-reader`](https://github.com/itsalissonsilva/lean-ember/tree/parallel-reader)), took
  full Mathlib with `--jobs 4` from 145 s to 141 s on a GitHub runner, and was no faster with 3
  jobs (142 s and 144 s). The reader waited only 15 ms for the decoder in one of these runs: the
  limit is the rest of its work, such as interning.

## The Arena

The [Arena](https://arena.lean-lang.org/) ranks checkers by soundness and completeness, then
by the time of the `mathlib` test: a virtual CPU time from instruction counts (6.0G
instructions per second), which "does not reflect parallel processing capabilities that some
checkers may use". Wall time is recorded, not ranked. Several processes are not forbidden
(checkers run unsandboxed), but `perf stat` counts the user-space instructions of every
child process and thread, so workers do not improve the ranked time and can raise it a
little (each worker rebuilds its caches). Timeouts of the real-world and performance tests
are set from the official checker's wall times and enforced on wall time, which workers do
help. Checkers run on an 8 vCPU, 16 GB runner (`nscloud-ubuntu-22.04-amd64-8x16`, per
[lean-kernel-arena](https://github.com/leanprover/lean-kernel-arena)'s
`.github/workflows/build-and-deploy.yml`). Hence the default of one job.

## Tests

See [DEVELOPMENT.md](DEVELOPMENT.md#worker-processes).

## References

- [AnTT parallelism notes](https://github.com/anthropics/rattle/blob/main/antt/docs/parallelism.md):
  declaration-level tasks on a work-stealing pool, a shared append-only term arena with
  per-task memo tables and scratch space.
