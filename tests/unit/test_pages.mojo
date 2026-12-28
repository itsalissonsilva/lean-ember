"""Lists of pages.mojo long enough for huge pages, against what they must hold."""

from mojolean.pages import HUGE_MIN, filled, push


def main() raises:
    for n in [0, 1, 1000, 1 << 19, (1 << 19) + 1, 1_500_001]:
        var list = filled(n, UInt64(n))
        if len(list) != n:
            raise Error("filled: wrong length")
        for x in list:
            if x != UInt64(n):
                raise Error("filled: wrong value")

    var numbers = List[UInt64]()
    for i in range(3_000_000):
        push(numbers, UInt64(i))
    for i in range(len(numbers)):
        if numbers[i] != UInt64(i):
            raise Error("push: wrong value")
    if len(numbers) != 3_000_000 or len(numbers) * 8 < HUGE_MIN:
        raise Error("push: wrong length")

    var strings = List[String]()
    for i in range(300_000):
        push(strings, String("a string too long to be stored in place: ", i))
    for i in range(len(strings)):
        if strings[i] != String("a string too long to be stored in place: ", i):
            raise Error("push: wrong string")
    print("ok pages")
