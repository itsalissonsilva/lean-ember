"""`_next_app` reads the same from a line as `_app_record`, if the index is the next one."""

from std.testing import assert_equal, assert_true
from mojolean.json import NextIndex, char
from mojolean.loader import _app_record, _next_app


def app[T: Writable](arg: T, f: T, index: T) -> List[UInt8]:
    """The line of an application, and room for what is read after it."""
    var line = String(t'{{"app":{{"arg":{arg},"fn":{f}}},"ie":{index}}}\n')
    var bytes = List[UInt8](line.as_bytes())
    bytes.resize(len(bytes) + 64, char[" "])
    return bytes^


def same(line: List[UInt8], next: NextIndex) raises -> Bool:
    """Check that if `_next_app` takes the line, `_app_record` does and finds the same."""
    var p = line.unsafe_ptr()
    var at = 0
    var f = 0
    var arg = 0
    if not _next_app(p, at, f, arg, next):
        assert_equal(at, 0)
        return False
    var at2 = 0
    var f2 = 0
    var arg2 = 0
    var index = 0
    assert_true(_app_record(p, at2, f2, arg2, index))
    assert_equal((at, f, arg, next.value), (at2, f2, arg2, index))
    return True


def test_numbers() raises:
    var ends = List[Int]()
    var power = 1
    for _ in range(10):
        for d in [-1, 0, 1]:
            ends.append(power + d)
        power *= 10
    var next = NextIndex()
    for index in ends:
        next.be(index)
        for f in ends:
            for arg in ends:
                assert_equal(same(app(arg, f, index), next), max(index, f, arg) < 10**8)
        assert_true(not same(app(1, 2, index + 1), next))


def test_consecutive() raises:
    """One after another, the same or after a jump."""
    var next = NextIndex()
    for start in [0, 99_990, 9_999_980, 99_999_990]:
        for index in range(start, start + (12_000 if start == 0 else 30)):
            for _ in range(2):
                next.be(index)
                assert_equal(same(app(7, 8, index), next), index < 10**8)


def test_other_bytes() raises:
    for numbers in [(3, 45, 678), (12345678, 7, 99999999), (1, 87654321, 10)]:
        var next = NextIndex()
        next.be(numbers[2])
        var line = app(numbers[0], numbers[1], numbers[2])
        for i in range(len(line) - 64):
            var old = line[i]
            for byte in range(256):
                line[i] = UInt8(byte)
                _ = same(line, next)
            line[i] = old
        assert_true(same(line, next))


def test_no_digits() raises:
    var next = NextIndex()
    next.be(7)
    assert_true(same(app("5", "6", "7"), next))
    for line in [app("", "6", "7"), app("5", "", "7"), app("5", "6", ""), app("", "", "7")]:
        assert_true(not same(line, next))


def main() raises:
    test_numbers()
    test_consecutive()
    test_other_bytes()
    test_no_digits()
