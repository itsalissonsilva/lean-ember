# GPU experiments: workflow (not started)

GPU work is deliberately isolated from the checker and starts only after the CPU checker
handles the large Arena tests. Nothing on this page has been run yet; no GPU is available
locally.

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

## What is measured first

Before any kernel is written: a per-declaration time profile on Init, Std and Mathlib, and
on certificate-heavy developments, to find workloads where a single declaration dominates
and has data-parallel structure (closed `decide` computations, large Nat arithmetic,
whole-store hashing during import). A GPU experiment is justified only where such a
workload exists.

## Rules

- Every GPU kernel has a CPU twin with identical output; the checker's verdict never
  depends on whether the GPU path ran.
- Timing is end to end: transfers, synchronization, allocation and scheduling included.
- A GPU path is kept only if it shows a measured end-to-end gain on real exports.
