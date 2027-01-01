"""Work counters, compiled in only when built with `-D STATS`.

`scripts/build.sh -D STATS` builds a checker whose `--stats` flag prints the counters.
In the default build the counting code is removed at compile time.
"""

from std.sys import is_defined

comptime STATS = is_defined["STATS"]()


comptime COUNTERS: Array[StaticString, 7] = [
    "infer", "whnf", "whnf_core", "defeq", "closed_hits",
    "fast", "fast_left",  # the declarations the fast engine accepted, and those it left to tc.mojo
]


# The branch of `is_def_eq_core` that answers each call, counted in a -D STATS build
# (`same` is also counted by the identical-handle shortcut in `is_def_eq`).
# Counts are per call: `retry_whnf_core` forwards to a nested call, which is
# counted again, and lazy delta's nested calls are counted too.
comptime DEFEQ_BRANCHES: Array[StaticString, 17] = [
    "same",
    "quick",
    "bool_true",
    "quick_whnf_core",
    "proof_irrel",
    "lazy_delta_true",
    "lazy_delta_false",
    "const",
    "fvar",
    "proj",
    "retry_whnf_core",
    "app",
    "eta",
    "eta_struct",
    "string_lit",
    "unit_like",
    "not_equal",
]


def _index_of[n: Int, //, names: Array[StaticString, n]](name: StaticString) -> Int:
    comptime for i in range(n):
        comptime candidate = names[i]
        if candidate == name:
            return i
    return -1


struct Work(Movable):
    """How many times each of `COUNTERS`, and then of `DEFEQ_BRANCHES`, happened."""

    comptime SIZE = len(COUNTERS) + len(DEFEQ_BRANCHES)
    var counts: Array[Int, Self.SIZE]

    def __init__(out self):
        self.counts = Array[Int, Self.SIZE](fill=0)

    @always_inline
    def count[name: StaticString](mut self):
        comptime i = _index_of[COUNTERS](name)
        comptime assert i >= 0, "not in COUNTERS"
        comptime if STATS:
            self.counts[i] += 1

    @always_inline
    def settled[branch: StaticString](mut self):
        """Count the `is_def_eq`/`is_def_eq_core` branch that answered a call."""
        comptime i = _index_of[DEFEQ_BRANCHES](branch)
        comptime assert i >= 0, "not in DEFEQ_BRANCHES"
        comptime at = len(COUNTERS) + i
        comptime if STATS:
            self.counts[at] += 1

    def of[name: StaticString](self) -> Int:
        comptime i = _index_of[COUNTERS](name)
        comptime assert i >= 0, "not in COUNTERS"
        return self.counts[i]

    def add(mut self, counts: List[Int], base: List[Int]):
        for i in range(Self.SIZE):
            self.counts[i] += counts[i] - base[i]
