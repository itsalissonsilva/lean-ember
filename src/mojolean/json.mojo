"""A zero-copy JSON parser for lean4export NDJSON.

Each record (line) is parsed in place from the current input buffer into flat node arrays
that are reused from line to line: strings and object keys are byte
ranges into the buffer, so parsing allocates nothing per record. Strings are decoded
(escapes resolved) only when a caller asks for their value.
"""

from std.bit import count_trailing_zeros
from std.memory import bitcast, pack_bits

comptime LINE_SCAN = 32
"""Bytes compared at a time in the search for the end of a line."""

comptime ESCAPED_NAME = "DECLINE: escape in the name of a member"

comptime char[text: StaticString]: UInt8 = _char[text]()
"""The byte of an ASCII character, as in `char["{"]`."""

comptime UINT64_DECIMAL_PREFIX: UInt64 = 1844674407370955161
comptime INT_MAX_UNSIGNED: UInt64 = 0x7FFFFFFFFFFFFFFF


def _char[text: StaticString]() -> UInt8:
    comptime assert text.byte_length() == 1, "expected one ASCII character"
    return text.as_bytes()[0]


enum JsonKind(Equatable, TrivialRegisterPassable):
    case NULL
    case FALSE
    case TRUE
    case INT
    case STR
    case ARR
    case OBJ
    case FLOAT
    case NEG_INT
    case INT_OVERFLOW


@always_inline
def _append_overflows(value: UInt64, digit: UInt64) -> Bool:
    return value > UINT64_DECIMAL_PREFIX or (value == UINT64_DECIMAL_PREFIX and digit > 5)


@always_inline
def _word(p: ImmPointer[UInt8, _], at: Int) -> UInt64:
    """The 8 bytes at `at`, the first one lowest."""
    return bitcast[DType.uint64, 1](p.unsafe_offset(at).unsafe_load[8]())


def _literal_word(literal: StaticString, start: Int) -> UInt64:
    """Up to 8 bytes of `literal` from `start` on, the last one highest."""
    var bytes = literal.as_bytes()
    var word: UInt64 = 0
    for i in range(start, min(start + 8, len(bytes))):
        word = (word >> 8) | (UInt64(bytes[i]) << 56)
    return word


@always_inline
def differs[literal: StaticString](p: ImmPointer[UInt8, _], at: Int) -> UInt64:
    """0 if the bytes at `at` are `literal`. Reads up to 7 bytes after them."""
    comptime n = literal.byte_length()
    var bad: UInt64 = 0
    comptime for i in range(0, n, 8):
        comptime word = _literal_word(literal, i)
        # The bytes after the literal are shifted out
        bad |= (_word(p, at + i) << UInt64(8 * max(0, i + 8 - n))) ^ word
    return bad


@always_inline
def skip[literal: StaticString](p: ImmPointer[UInt8, _], mut at: Int, mut bad: UInt64):
    """Move past `literal`, and set `bad` if it is not there."""
    bad |= differs[literal](p, at)
    at += literal.byte_length()


@always_inline
def short_number(p: ImmPointer[UInt8, _], mut at: Int, mut bad: UInt64) -> Int:
    """Move past a number of 1 to 9 digits, and set `bad` if there is none. After 9 digits it stops,
    so what follows must be matched too. Reads 9 bytes at most."""
    var x = _word(p, at) ^ 0x3030303030303030  # a digit's byte is its value
    # The top bit of each byte above 9. A carry only reaches bytes after the first such one
    var others = ((x + 0x7676767676767676) | x) & 0x8080808080808080
    if others != 0:
        var bits = Int(count_trailing_zeros(others)) - 7
        if bits == 0:
            bad = 1
            return 0
        at += bits >> 3
        return Int(_eight_digits(x << UInt64(64 - bits)))
    var v = Int(_eight_digits(x))
    at += 8
    var ninth = p.unsafe_offset(at)[] - char["0"]
    if ninth <= 9:
        v = v * 10 + Int(ninth)
        at += 1
    return v


@always_inline
def string_stops(p: ImmPointer[UInt8, _], at: Int) -> UInt64:
    """0 if the 8 bytes at `at` are plain in a string. Otherwise the lowest bit set is the top one of
    the first byte that is a quote, a backslash, a control character or not ASCII."""
    comptime ONES: UInt64 = 0x0101010101010101
    var w = _word(p, at)
    var quote = w ^ (ONES * UInt64(char['"']))
    var slash = w ^ (ONES * UInt64(char["\\"]))
    # A borrow only reaches bytes after the first such one
    return (w | (w - ONES * 0x20) | (quote - ONES) | (slash - ONES)) & (ONES * 0x80)


@always_inline
def _eight_digits(x: UInt64) -> UInt64:
    """The number whose digits are the bytes of `x`, the first one lowest: joins pairs of digits,
    then pairs of those, then the two halves."""
    var v = (x * 10 + (x >> 8)) & 0x00FF00FF00FF00FF
    v = (v * 100 + (v >> 16)) & 0x0000FFFF0000FFFF
    return (v * 10000 + (v >> 32)) & 0xFFFFFFFF


struct Json(Movable):
    var buf: List[UInt8]
    var kind: List[JsonKind]
    var ival: List[UInt64]
    var s_start: List[Int]  # string value byte range
    var s_end: List[Int]
    var s_esc: List[Bool]
    var k_start: List[Int]  # object member key byte range
    var k_end: List[Int]  # -1 if the key has escapes
    var first: List[Int]
    var next: List[Int]
    var pos: Int
    var end: Int

    def __init__(out self, var buf: List[UInt8]):
        self.buf = buf^
        self.kind = List[JsonKind]()
        self.ival = List[UInt64]()
        self.s_start = List[Int]()
        self.s_end = List[Int]()
        self.s_esc = List[Bool]()
        self.k_start = List[Int]()
        self.k_end = List[Int]()
        self.first = List[Int]()
        self.next = List[Int]()
        self.pos = 0
        self.end = 0

    def size(self) -> Int:
        return len(self.buf)

    def line_end(self, start: Int, limit: Int) -> Int:
        """Find the next newline between `start` and `limit`, or return `limit`."""
        debug_assert(0 <= start and limit <= len(self.buf))
        var i = start
        var p = self.buf.unsafe_ptr()
        while i + LINE_SCAN <= limit:
            var newlines = p.unsafe_offset(i).unsafe_load[LINE_SCAN]().eq(char["\n"])
            if any(newlines):
                return i + Int(count_trailing_zeros(pack_bits(newlines)))
            i += LINE_SCAN
        while i < limit and p.unsafe_offset(i)[] != char["\n"]:
            i += 1
        return i

    def parse(mut self, start: Int, end: Int) raises -> Int:
        self.kind.clear()
        self.ival.clear()
        self.s_start.clear()
        self.s_end.clear()
        self.s_esc.clear()
        self.k_start.clear()
        self.k_end.clear()
        self.first.clear()
        self.next.clear()
        self.pos = start
        self.end = end
        var root = self._value()
        self.c_end()
        return root

    def _new(mut self, k: JsonKind) -> Int:
        self.kind.append(k)
        self.ival.append(0)
        self.s_start.append(0)
        self.s_end.append(0)
        self.s_esc.append(False)
        self.k_start.append(0)
        self.k_end.append(0)
        self.first.append(-1)
        self.next.append(-1)
        return len(self.kind) - 1

    @always_inline
    def _ws(mut self):
        while self.pos < self.end:
            var c = self.buf.unsafe_get(self.pos)
            if c == char[" "] or c == char["\t"] or c == char["\r"]:
                self.pos += 1
            else:
                break

    @always_inline
    def _expect(mut self, c: UInt8) raises:
        self._ws()
        if self.pos >= self.end or self.buf.unsafe_get(self.pos) != c:
            raise Error("malformed JSON")
        self.pos += 1

    def _scan_string(mut self) raises -> Tuple[Int, Int, Bool]:
        """At an opening quote: return the content range and whether it has escapes."""
        self._ws()
        if self.pos >= self.end or self.buf[self.pos] != char['"']:
            raise Error("expected JSON string")
        self.pos += 1
        var s = self.pos
        var esc = False
        while True:
            if self.pos >= self.end:
                raise Error("unterminated JSON string")
            var c = self.buf.unsafe_get(self.pos)
            if c == char['"']:
                break
            if c == char["\\"]:
                esc = True
                self.pos += 1
                if self.pos >= self.end:
                    raise Error("REJECT: incomplete JSON string escape")
                var x = self.buf[self.pos]
                self.pos += 1
                if x == char["u"]:
                    self.pos = _unicode_escape(self.buf, self.pos, self.end)[1]
                elif (
                    x != char['"'] and x != char["/"] and x != char["\\"] and x != char["b"]
                    and x != char["f"] and x != char["n"] and x != char["r"] and x != char["t"]
                ):
                    raise Error("REJECT: invalid JSON string escape")
            elif c < 0x20:
                raise Error("REJECT: unescaped control character in JSON string")
            elif c >= 0x80:
                self.pos = _utf8_char_end(self.buf, self.pos, self.end)
            else:
                self.pos += 1
        var e = self.pos
        self.pos += 1
        return (s, e, esc)

    def _value(mut self) raises -> Int:
        self._ws()
        if self.pos >= self.end:
            raise Error("unexpected end of JSON")
        var c = self.buf[self.pos]
        if c == char["{"]:
            self.pos += 1
            var obj = self._new(.OBJ)
            self._ws()
            if self.pos < self.end and self.buf[self.pos] == char["}"]:
                self.pos += 1
                return obj
            var last = -1
            while True:
                var kr = self._scan_string()
                self._expect(char[":"])
                var v = self._value()
                self.k_start[v] = kr[0]
                self.k_end[v] = -1 if kr[2] else kr[1]
                if last < 0:
                    self.first[obj] = v
                else:
                    self.next[last] = v
                last = v
                self._ws()
                if self.pos < self.end and self.buf[self.pos] == char[","]:
                    self.pos += 1
                    continue
                self._expect(char["}"])
                return obj
        if c == char["["]:
            self.pos += 1
            var arr = self._new(.ARR)
            self._ws()
            if self.pos < self.end and self.buf[self.pos] == char["]"]:
                self.pos += 1
                return arr
            var last = -1
            while True:
                var v = self._value()
                if last < 0:
                    self.first[arr] = v
                else:
                    self.next[last] = v
                last = v
                self._ws()
                if self.pos < self.end and self.buf[self.pos] == char[","]:
                    self.pos += 1
                    continue
                self._expect(char["]"])
                return arr
        if c == char['"']:
            var r = self._scan_string()
            var n = self._new(.STR)
            self.s_start[n] = r[0]
            self.s_end[n] = r[1]
            self.s_esc[n] = r[2]
            return n
        var scalar = self._scalar()
        var n = self._new(scalar[0])
        self.ival[n] = scalar[1]
        return n

    def _scalar(mut self) raises -> Tuple[JsonKind, UInt64]:
        """Read `true`, `false`, `null` or a number, whose value is only right if it is an integer
        that fits. Zeros may lead a number."""
        var c = self.buf[self.pos]
        if c == char["t"]:
            self._literal("true")
            return (JsonKind.TRUE, 0)
        if c == char["f"]:
            self._literal("false")
            return (JsonKind.FALSE, 0)
        if c == char["n"]:
            self._literal("null")
            return (JsonKind.NULL, 0)
        var kind = JsonKind.INT
        if c == char["-"]:
            kind = .NEG_INT
            self.pos += 1
        var start = self.pos
        self._digits()
        var v: UInt64 = 0
        for i in range(start, self.pos):
            var digit = UInt64(self.buf[i] - char["0"])
            if _append_overflows(v, digit):
                if kind == .INT:
                    kind = .INT_OVERFLOW
                break
            v = v * 10 + digit
        if self.pos < self.end and self.buf[self.pos] == char["."]:
            kind = .FLOAT
            self.pos += 1
            self._digits()
        if self.pos < self.end and self.buf[self.pos] | 32 == char["e"]:  # or E
            kind = .FLOAT
            self.pos += 1
            if self.pos < self.end and (self.buf[self.pos] == char["+"] or self.buf[self.pos] == char["-"]):
                self.pos += 1
            self._digits()
        return (kind, v)

    def _literal(mut self, text: StaticString) raises:
        """Move past `text`."""
        for b in text.as_bytes():
            if self.pos >= self.end or self.buf[self.pos] != b:
                raise Error("malformed JSON")
            self.pos += 1

    def _digits(mut self) raises:
        """Move past one or more digits."""
        var start = self.pos
        while self.pos < self.end and self.buf[self.pos] - char["0"] <= 9:
            self.pos += 1
        if self.pos == start:
            raise Error("malformed JSON")

    # -- cursor API: direct decoding without building nodes (fast path) --
    # The hot ones are inlined, since a call copies every field of this struct in and out.

    @always_inline
    def cur_begin(mut self, start: Int, end: Int):
        debug_assert(0 <= start and end <= len(self.buf))
        self.pos = start
        self.end = end

    def c_end(mut self) raises:
        """Check that the record ends here."""
        self._ws()
        if self.pos != self.end:
            raise Error("trailing characters in JSON record")

    def c_expect(mut self, c: UInt8) raises:
        self._expect(c)

    @always_inline
    def c_key(mut self) raises -> Tuple[Int, Int]:
        """Read `"key":` and return the key's byte range."""
        var r = self._scan_string()
        if r[2]:
            raise Error(ESCAPED_NAME)
        self._expect(char[":"])
        return (r[0], r[1])

    @always_inline
    def c_is(self, r: Tuple[Int, Int], lit: StringSpan) -> Bool:
        var kb = lit.as_bytes()
        var n = r[1] - r[0]
        if n != len(kb):
            return False
        for i in range(n):
            if self.buf.unsafe_get(r[0] + i) != kb.unsafe_get(i):
                return False
        return True

    @always_inline
    def c_int(mut self) raises -> Int:
        var value = self.c_uint()
        if value > INT_MAX_UNSIGNED:
            raise Error("REJECT: export integer exceeds the signed 64-bit range")
        return Int(value)

    @always_inline
    def c_uint(mut self) raises -> UInt64:
        self._ws()
        debug_assert(self.end <= len(self.buf))
        var v: UInt64 = 0
        var start = self.pos
        var i = start
        if i < self.end and self.buf.unsafe_get(i) == char["-"]:
            raise Error("REJECT: expected a nonnegative integer in export")
        # 19 digits always fit
        var short = min(self.end, start + 19)
        while i < short:
            var digit = self.buf.unsafe_get(i) - char["0"]  # wraps, so other bytes are above 9
            if digit > 9:
                break
            v = v * 10 + UInt64(digit)
            i += 1
        if i == start + 19:
            return self._long_uint(v)
        if i == start:
            raise Error("expected integer in export")
        self.pos = i
        return v

    @no_inline
    def _long_uint(mut self, first: UInt64) raises -> UInt64:
        """The rest of an integer of 19 digits or more, whose first 19 have been read."""
        var v = first
        self.pos += 19
        while self.pos < self.end:
            var digit = self.buf.unsafe_get(self.pos) - char["0"]
            if digit > 9:
                break
            if _append_overflows(v, UInt64(digit)):
                raise Error("REJECT: export integer exceeds the unsigned 64-bit range")
            v = v * 10 + UInt64(digit)
            self.pos += 1
        return v

    def c_string(mut self) raises -> Tuple[Int, Int, Bool]:
        return self._scan_string()

    @always_inline
    def c_more(mut self, close: UInt8) raises -> Bool:
        """After a member/element: True if a comma follows, False if `close` was consumed."""
        self._ws()
        if self.pos < self.end and self.buf[self.pos] == char[","]:
            self.pos += 1
            return True
        self._expect(close)
        return False

    def c_skip(mut self) raises:
        """Skip one JSON value of any kind."""
        self._ws()
        if self.pos >= self.end:
            raise Error("expected JSON value")
        var c = self.buf[self.pos]
        if c == char['"']:
            _ = self._scan_string()
            return
        if c == char["{"] or c == char["["]:
            var close = char["}"] if c == char["{"] else char["]"]
            self.pos += 1
            self._ws()
            if self.pos < self.end and self.buf[self.pos] == close:
                self.pos += 1
                return
            while True:
                if c == char["{"]:
                    _ = self._scan_string()
                    self._expect(char[":"])
                self.c_skip()
                if not self.c_more(close):
                    return
        _ = self._scalar()

    def range_string(self, s: Int, e: Int, esc: Bool) raises -> String:
        """Decode the string with content range [s, e)."""
        var out = List[UInt8](capacity=e - s)
        var i = s
        if not esc:
            while i < e:
                out.append(self.buf[i])
                i += 1
            return String(unsafe_from_utf8=out)
        while i < e:
            var c = self.buf[i]
            i += 1
            if c != char["\\"]:
                out.append(c)
                continue
            var x = self.buf[i]
            i += 1
            if x == char["n"]:
                out.append(char["\n"])
            elif x == char["t"]:
                out.append(char["\t"])
            elif x == char["r"]:
                out.append(char["\r"])
            elif x == char["b"]:
                out.append(char["\b"])
            elif x == char["f"]:
                out.append(char["\f"])
            elif x == char["u"]:
                var decoded = _unicode_escape(self.buf, i, e)
                i = decoded[1]
                _utf8(out, decoded[0])
            else:
                out.append(x)
        return String(unsafe_from_utf8=out)

    # -- accessors --

    def _key_is(self, node: Int, key: StringSpan) raises -> Bool:
        var kb = key.as_bytes()
        var s = self.k_start[node]
        if self.k_end[node] < 0:
            raise Error(ESCAPED_NAME)
        var n = self.k_end[node] - s
        if n != len(kb):
            return False
        for i in range(n):
            if self.buf[s + i] != kb[i]:
                return False
        return True

    def get(self, obj: Int, key: StringSpan) raises -> Int:
        """Member `key` of object `obj`, or -1. Rejects a repeated one, as `_once` does (loader.mojo)."""
        if obj < 0 or self.kind[obj] != .OBJ:
            return -1
        var found = -1
        var c = self.first[obj]
        while c >= 0:
            if self._key_is(c, key):
                if found >= 0:
                    raise Error("REJECT: repeated member in an export record")
                found = c
            c = self.next[c]
        return found

    def has(self, obj: Int, key: StringSpan) raises -> Bool:
        return self.get(obj, key) >= 0

    def int_of(self, v: Int) raises -> Int:
        var value = self.uint_of(v)
        if value > INT_MAX_UNSIGNED:
            raise Error("REJECT: export integer exceeds the signed 64-bit range")
        return Int(value)

    def uint_of(self, v: Int) raises -> UInt64:
        if v >= 0:
            match self.kind[v]:
                case .INT:
                    return self.ival[v]
                case .NEG_INT:
                    raise Error("REJECT: expected a nonnegative integer in export")
                case .INT_OVERFLOW:
                    raise Error("REJECT: export integer exceeds the unsigned 64-bit range")
                case .NULL | .FALSE | .TRUE | .STR | .ARR | .OBJ | .FLOAT:
                    pass
        raise Error("expected integer in export")

    def int_at(self, obj: Int, key: StringSpan) raises -> Int:
        return self.int_of(self.get(obj, key))

    def str_eq(self, v: Int, s: StringSpan) -> Bool:
        """Is node `v` a string equal to `s` (compared as raw bytes)?"""
        if v < 0 or self.kind[v] != .STR:
            return False
        var sb = s.as_bytes()
        var st = self.s_start[v]
        var n = self.s_end[v] - st
        if n != len(sb):
            return False
        for i in range(n):
            if self.buf[st + i] != sb[i]:
                return False
        return True

    def string_of(self, v: Int) raises -> String:
        if v < 0 or self.kind[v] != .STR:
            raise Error("expected string in export")
        return self.range_string(self.s_start[v], self.s_end[v], self.s_esc[v])

    def str_at(self, obj: Int, key: StringSpan) raises -> String:
        return self.string_of(self.get(obj, key))

    def bool_at(self, obj: Int, key: StringSpan) raises -> Bool:
        var v = self.get(obj, key)
        if v >= 0 and self.kind[v] == .TRUE:
            return True
        if v < 0 or self.kind[v] != .FALSE:
            raise Error("REJECT: missing or invalid flag: ", key)
        return False

    def elems(self, arr: Int) raises -> List[Int]:
        if arr < 0 or self.kind[arr] != .ARR:
            raise Error("expected array in export")
        var out = List[Int]()
        var c = self.first[arr]
        while c >= 0:
            out.append(c)
            c = self.next[c]
        return out^


def _hex4(buf: List[UInt8], i: Int, end: Int) raises -> UInt32:
    if end - i < 4:
        raise Error("incomplete Unicode escape in JSON string")
    var r: UInt32 = 0
    for j in range(4):
        var c = buf[i + j]
        r <<= 4
        if c >= char["0"] and c <= char["9"]:
            r |= UInt32(c - char["0"])
        elif c >= char["a"] and c <= char["f"]:
            r |= UInt32(c - char["a"] + 10)
        elif c >= char["A"] and c <= char["F"]:
            r |= UInt32(c - char["A"] + 10)
        elif c == char['"']:
            raise Error("incomplete Unicode escape in JSON string")
        else:
            raise Error("REJECT: invalid hexadecimal digit in JSON string escape")
    return r


def _unicode_escape(buf: List[UInt8], i: Int, end: Int) raises -> Tuple[UInt32, Int]:
    var hi = _hex4(buf, i, end)
    var next = i + 4
    if hi < 0xD800 or hi >= 0xE000:
        return (hi, next)
    if hi >= 0xDC00 or next + 1 >= end or buf[next] != char["\\"] or buf[next + 1] != char["u"]:
        raise Error("REJECT: unpaired Unicode surrogate in JSON string")
    var lo = _hex4(buf, next + 2, end)
    if lo < 0xDC00 or lo >= 0xE000:
        raise Error("REJECT: unpaired Unicode surrogate in JSON string")
    return (0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00), next + 6)


def _utf8_char_end(buf: List[UInt8], i: Int, end: Int) raises -> Int:
    var lead = buf[i]
    if lead < 0xC2 or lead > 0xF4:
        raise Error("REJECT: invalid UTF-8 in JSON string")
    var size = 2 if lead < 0xE0 else (3 if lead < 0xF0 else 4)
    if end - i < size:
        raise Error("REJECT: incomplete UTF-8 in JSON string")
    var second = buf[i + 1]
    if ((lead == 0xE0 and second < 0xA0) or (lead == 0xED and second > 0x9F)
        or (lead == 0xF0 and second < 0x90) or (lead == 0xF4 and second > 0x8F)):
        raise Error("REJECT: invalid Unicode scalar in JSON string")
    for j in range(i + 1, i + size):
        if buf[j] < 0x80 or buf[j] > 0xBF:
            raise Error("REJECT: invalid UTF-8 continuation byte in JSON string")
    return i + size


def _utf8(mut out: List[UInt8], cp: UInt32):
    if cp < 0x80:
        out.append(UInt8(cp))
    elif cp < 0x800:
        out.append(UInt8(0xC0 | (cp >> 6)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    elif cp < 0x10000:
        out.append(UInt8(0xE0 | (cp >> 12)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
    else:
        out.append(UInt8(0xF0 | (cp >> 18)))
        out.append(UInt8(0x80 | ((cp >> 12) & 0x3F)))
        out.append(UInt8(0x80 | ((cp >> 6) & 0x3F)))
        out.append(UInt8(0x80 | (cp & 0x3F)))
