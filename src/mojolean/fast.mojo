"""The fast engine (docs/NBE.md): it accepts a declaration or leaves it to the checker of
tc.mojo, which decides from scratch, so every rejection and every message comes from there.
"""

from std.sys import is_defined
from mojolean.kernel import Kernel
from mojolean.store import NONE

# `--engine`: which engine checks a queued declaration.
comptime ENGINE_BASE: UInt8 = 0  # tc.mojo only
comptime ENGINE_FAST: UInt8 = 1  # tc.mojo only for what the fast engine does not accept
comptime ENGINE_BOTH: UInt8 = 2  # both; it is an error if only the fast engine accepts

comptime ENGINES_DISAGREE = "only the fast engine accepts this declaration: "

# A planted bug, for tests/unit/test_engine.py: the fast engine accepts everything.
comptime FAST_BUG = is_defined["FAST_BUG"]()


def fast_accepts(
    mut k: Kernel, lparams: List[UInt32], safety: UInt8, type: UInt32, value: UInt32, theorem: Bool
) -> Bool:
    """Whether the declaration is well typed: `type` is a type (a proposition for a `theorem`),
    `value`, unless `NONE`, has it, and neither uses a constant that `safety` rules out. False
    decides nothing. The per-declaration state of `k` (`lparams`, `safety`, caches) is still an
    earlier declaration's. Nothing is implemented yet."""
    comptime if FAST_BUG:
        return True
    return False
