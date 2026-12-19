"""Check that an exhausted universe comparison gives a decline."""

from mojolean.store import LevelStore


def main() raises:
    var levels = LevelStore()
    var one = levels.succ(0)
    if not levels.leq(0, one) or levels.leq(one, 0):
        raise Error("incorrect comparison with universe zero")

    var with_params: UInt32 = 0
    for i in range(17):
        var param = levels.param(UInt32(i + 1))
        var branch = levels.imax_raw(one, param)
        with_params = levels.max_simp(with_params, branch)
    try:
        _ = levels.leq(with_params, one)
    except error:
        if String(error).startswith("DECLINE:"):
            return
        raise error
    raise Error("exhausted universe comparison must decline")
