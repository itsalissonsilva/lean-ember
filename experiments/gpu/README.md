# GPU experiment: hash-consing in bulk

Isolated from the checker. It runs on a laptop's Intel UHD 630 with a patched Mojo 1.4 nightly
([modular/modular#8176](https://github.com/modular/modular/pull/8176)); the checker stays on the
pinned Mojo.

| File | Purpose |
| --- | --- |
| `publish.mojo` | Does the loser of a CAS see what the winner wrote before it? |
| `dump.mojo` | Writes the expression nodes of an export (built with the pinned Mojo and `-I src`) |
| `table.mojo` | Builds the table on the GPU and on one CPU core, and compares every answer |
| `run.sh` | Runs a file on the Intel GPU of the laptop |

## Results

Core i7-8750H, Lean 4.36 exports, best of 3 runs. The GPU time includes both copies. All answers
match the CPU's.

| Batch | Nodes asked | CPU, one core | GPU |
| --- | --- | --- | --- |
| init | 6.3 M | 131 ms | 86 ms |
| std | 10.2 M | 206 ms | 157 ms |
| init, each node 3 times | 18.8 M | 536 ms | 288 ms |

- `publish.mojo`: no incomplete read in 18 million, with relaxed or sequential ordering. This is
  a test on one GPU, not a guarantee; `table.mojo` doesn't depend on it.
- 32-bit and 64-bit slots take the same time.
- No launch took more than 15 ms.

## Conclusion

Not worth moving to the GPU by itself. In the checker, `ExprStore.intern` and the growth of its
table take about 5% of the time on `init` and `std`, so no GPU can gain more than that. The checker
also asks for one node at a time and needs the answer at once, so it has no batches to send.
