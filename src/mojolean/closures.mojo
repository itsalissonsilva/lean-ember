"""Delayed substitutions for checking a declaration. Environment zero is empty."""

from mojolean.hashmap import U64Scratch


@fieldwise_init
struct Value(ImplicitlyCopyable, Movable):
    var term: UInt32
    var env: UInt32

    @always_inline
    def key(self) -> UInt64:
        return (UInt64(self.term) << 32) | UInt64(self.env)


@fieldwise_init
struct Binding(Copyable, Movable):
    var value: Value
    var tail: UInt32


struct Closures(Movable):
    var cells: List[Binding]
    var types: List[Value]
    var inferred: U64Scratch
    var quoted: U64Scratch

    def __init__(out self):
        self.cells = List[Binding]()
        self.types = List[Value]()
        self.inferred = U64Scratch()
        self.quoted = U64Scratch()

    def clear(mut self):
        self.cells.clear()
        self.types.clear()
        self.inferred.clear()
        self.quoted.clear()

    @always_inline
    def push(mut self, env: UInt32, value: Value) -> UInt32:
        self.cells.append(Binding(value, env))
        return UInt32(len(self.cells))

    @always_inline
    def lookup(self, var env: UInt32, index: UInt32) -> Value:
        for _ in range(Int(index)):
            env = self.cells[Int(env) - 1].tail
        return self.cells[Int(env) - 1].value
