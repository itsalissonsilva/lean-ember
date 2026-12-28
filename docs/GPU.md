# GPU experiments

**The checker does not use a GPU, and no GPU work is planned for now.** The one kernel tried
could save only about 7% of the time, and work on the CPU still returns far more.

| Question | Finding |
| --- | --- |
| Is hash-consing in bulk faster on a GPU? | Yes, 1.3 to 1.9 times faster than one CPU core on a laptop's Intel UHD 630, copies included ([code and results](https://github.com/itsalissonsilva/lean-ember/tree/gpu-experiments/experiments/gpu)). But hash-consing expressions takes only about 7% of the checker's time on `init` and `std`, and the checker needs each answer before it asks for the next. |
| Is there enough parallel work? | Only across declarations. In an ideal schedule of `init`, without one declaration that is a long chain, a declaration has about 11 evaluations ready at a time, and all of them together about 2,800. They must share one table of values: without it there are 2.3 times as many evaluations. |
| Could a GPU parse the export? | Probably: [prefix scans](https://chunkofcoal.com/posts/gpu-json/) can find the strings in JSON, the first step. But with one job reading takes only 15% of the time on Mathlib, and moving the decoding of the usual records to another process cut the time of reading alone by only 21% on `init` and 12% on `std`. |
| Do others gain from a GPU? | Little so far. [culean](https://github.com/wiwa/culean/blob/master/fullauto/dumbport/README.md#mathlib-results) takes 327 s on Mathlib with an RTX 4090, against 512 s on one CPU thread, and leaves 5% of the declarations undecided. Four CPU checkers in the [Arena](https://arena.lean-lang.org/) take under 10 s on 8 virtual CPUs, on a newer export. |

It is worth another look when either holds:

- The checker needs about as few instructions as the most frugal ones. On Mathlib in the Arena it
  took 923 billion (`fa1f93c`), and the five lowest take 67 to 99 billion.
- A real export spends most of its time on data-parallel work, such as closed `decide`
  computations or arithmetic on large Nat literals.

The idea left to try is the [fast engine](NBE.md) over thousands of declarations at once, in
rounds of small tasks on one shared table.

## Remote environment

| Option | Fit | To verify before committing |
| --- | --- | --- |
| Modal | Scriptable from Python, per-second billing, H100/A100/L4 | `pip install` the `mojo` version pinned in `pyproject.toml` in the image; driver ≥ 580 (CUDA 13), which Mojo GPU code requires |
| RunPod | Plain SSH into a container; any CUDA image | Same driver requirement; Ubuntu 22.04+ (glibc ≥ 2.34) |
| Google Colab | Free/cheap T4 or L4 | T4 is Turing (sm_75), the oldest architecture Mojo supports; driver version is not under our control |

Mojo's GPU support (as of Mojo 1.2): NVIDIA Turing–Blackwell with driver 580 or later, AMD CDNA2+/RDNA2+, Apple silicon.

Procedure, identical on any provider:

1. `uv sync --frozen` (pinned Mojo) and `scripts/build.sh` on the remote machine.
2. Run a GPU smoke test (`DeviceContext`, one kernel, one copy) and record driver, GPU and Mojo version.
3. Copy the export files (or rebuild them with `scripts/fetch-large.sh`).
4. Run the CPU checker first, then the experiment, on the same files; record both.

## Rules

- Every GPU kernel has a CPU twin with identical output; the checker's verdict never
  depends on whether the GPU path ran.
- Timing is end to end: transfers, synchronization, allocation and scheduling included.
- A GPU path is kept only if it shows a measured end-to-end gain on real exports.
