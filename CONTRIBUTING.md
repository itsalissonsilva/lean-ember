# Contributing to Lean Ember

Set up the pinned Mojo toolchain on Linux or WSL, then build and run the local tests.

```sh
bash scripts/setup.sh
bash scripts/test.sh
```

Run `bash scripts/test.sh --ci` to reproduce the GitHub checks against the pinned Arena suite. The [development guide](docs/DEVELOPMENT.md#tests) shows how to run a single export and how to check the Arena verdicts.

When changing a kernel rule, identify the corresponding Lean4Lean function and add a focused regression case if the suite misses the behavior. Preserve the existing Arena verdicts and use exit code `2` when the checker cannot reach a verdict. Keep Lean4Lean names where they make the rules easier to compare.

For Mojo store operations, use accessors such as `exprs.ga(e)` to pass field values to a method that mutates the store. Use `byte_length()` for the byte length of a `String`.

In the pull request, describe the behavior that changed and list the tests you ran. For performance changes, include before and after measurements on the same machine and input. Record the compiler version, verdict, elapsed time, and peak memory. [Existing benchmarks](docs/RESULTS.md)
