"""A compact expression printer for diagnostics (rejection messages and debugging)."""

from std.collections import List
from mojolean.store import (
    E_BVAR,
    E_FVAR,
    E_SORT,
    E_CONST,
    E_APP,
    E_LAM,
    E_PI,
    E_LET,
    E_NAT,
    E_STR,
    E_PROJ,
    L_ZERO,
    L_SUCC,
    L_MAX,
    L_IMAX,
    L_PARAM,
)
from mojolean.kernel import Kernel
from mojolean.bignat import nat_to_decimal


def pp_level(k: Kernel, l: UInt32) -> String:
    var kind = k.levels.kind[Int(l)]
    if kind == L_ZERO:
        return String("0")
    if kind == L_SUCC:
        var n = k.levels.offset(l)
        var b = k.levels.base(l)
        if b == 0:
            return String(n)
        return pp_level(k, b) + "+" + String(n)
    if kind == L_PARAM:
        return k.name_str(k.levels.ga(l))
    var op = "max" if kind == L_MAX else "imax"
    return "(" + op + " " + pp_level(k, k.levels.ga(l)) + " " + pp_level(k, k.levels.gb(l)) + ")"


def pp(k: Kernel, e: UInt32, limit: Int = 600) -> String:
    var out = String("")
    _pp(k, e, out, limit)
    if out.byte_length() >= limit:
        out += "…"
    return out


def _pp(k: Kernel, e: UInt32, mut out: String, limit: Int):
    if out.byte_length() >= limit:
        return
    var kind = k.exprs.kind[Int(e)]
    if kind == E_BVAR:
        out += "#" + String(k.exprs.ga(e))
    elif kind == E_FVAR:
        out += "x" + String(k.exprs.ga(e))
    elif kind == E_SORT:
        out += "Sort " + pp_level(k, k.exprs.ga(e))
    elif kind == E_CONST:
        out += k.name_str(k.exprs.ga(e))
        var ls = k.const_levels(e)
        if len(ls) > 0:
            out += ".{"
            for i in range(len(ls)):
                if i > 0:
                    out += ", "
                out += pp_level(k, ls[i])
            out += "}"
    elif kind == E_APP:
        out += "("
        _pp(k, k.exprs.app_fn(e), out, limit)
        var args = k.exprs.app_args(e)
        for i in range(len(args)):
            out += " "
            _pp(k, args[i], out, limit)
        out += ")"
    elif kind == E_LAM or kind == E_PI:
        out += "(fun " if kind == E_LAM else "(Π "
        out += ": "
        _pp(k, k.exprs.ga(e), out, limit)
        out += ", "
        _pp(k, k.exprs.gb(e), out, limit)
        out += ")"
    elif kind == E_LET:
        out += "(let : "
        _pp(k, k.exprs.ga(e), out, limit)
        out += " := "
        _pp(k, k.exprs.gb(e), out, limit)
        out += "; "
        _pp(k, k.exprs.gc(e), out, limit)
        out += ")"
    elif kind == E_NAT:
        out += nat_to_decimal(k.nats[Int(k.exprs.ga(e))])
    elif kind == E_STR:
        out += '"' + k.strs[Int(k.exprs.ga(e))] + '"'
    elif kind == E_PROJ:
        _pp(k, k.exprs.gc(e), out, limit)
        out += "." + String(k.exprs.gb(e) + 1)
