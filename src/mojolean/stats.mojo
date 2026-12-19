"""Work counters, compiled in only when built with `-D STATS`.

`scripts/build.sh -D STATS` builds a checker whose `--stats` flag prints the counters.
In the default build the counting code is removed at compile time.
"""

from std.sys import is_defined

comptime STATS = is_defined["STATS"]()
