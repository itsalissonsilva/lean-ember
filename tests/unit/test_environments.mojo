"""Randomized test of environments against lists: one id for equal ones, and what each walk finds."""

from mojolean.hashmap import EMPTY32
from mojolean.values import ENV_NONE, ValueStore, pair
from std.random import random_ui64, seed
from std.testing import assert_equal, assert_raises


def main() raises:
    seed(5)
    var v = ValueStore()
    for _ in range(3):
        v.clear()
        var envs: List[UInt32] = [ENV_NONE]
        for r in [(3, 1), (3, 2), (4, 1)]:
            assert_equal(v.root(UInt32(r[0]), UInt32(r[1])), EMPTY32)
            envs.append(v.new_root(UInt32(r[0]), UInt32(r[1]), False))
        assert_equal(v.new_root(5, 1, True), ENV_NONE)
        assert_equal(v.root(5, 1), ENV_NONE)
        assert_equal(v.root(3, 1), envs[1])
        assert_equal(v.root_params(envs[2]), 3)
        assert_equal(v.root_levels(envs[2]), 2)
        var roots = envs.copy()
        var values: List[List[UInt32]] = [[], [], [], []]  # of each, the last one first
        var ids = Dict[UInt64, UInt32]()
        for _ in range(20_000):
            # mostly near the last one, so that some are long
            var n = len(envs)
            var first = max(0, n - 8) if random_ui64(0, 3) > 0 else 0
            var i = Int(random_ui64(UInt64(first), UInt64(n - 1)))
            var x = v.nat(UInt32(random_ui64(0, 5)))
            var env = v.push(envs[i], x)
            var key = pair(envs[i], x)
            if key in ids:
                assert_equal(env, ids[key])
                continue
            assert_equal(Int(env), len(envs))  # a new one, not that of another
            ids[key] = env
            envs.append(env)
            roots.append(roots[i])
            var all: List[UInt32] = [x]
            all.extend(values[i].copy())
            values.append(all^)
        var longest = 0
        for i in range(len(envs)):
            ref all = values[i]
            assert_equal(v.env_root(envs[i]), roots[i])
            assert_equal(v.drop(envs[i], len(all) + Int(random_ui64(0, 9))), roots[i])
            for j in range(len(all)):
                assert_equal(v.bound(envs[i], UInt32(j)), all[j])
            with assert_raises():
                _ = v.bound(envs[i], UInt32(len(all) + Int(random_ui64(0, 9))))
            longest = max(longest, len(all))
        print("ok environments:", len(envs), "the longest of", longest, "values")
