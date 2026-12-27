"""A compact expression printer for diagnostics (rejection messages and debugging)."""

from mojolean.kernel import Kernel
from mojolean.bignat import nat_to_decimal


def pp_level(k: Kernel, l: UInt32) -> String:
    var kind = k.levels.k(l)
    match kind:
        case .ZERO:
            return String("0")
        case .SUCC:
            var n = k.levels.offset(l)
            var b = k.levels.base(l)
            if b == 0:
                return String(n)
            return pp_level(k, b) + "+" + String(n)
        case .PARAM:
            return k.name_str(k.levels.ga(l))
        case .MAX | .IMAX:
            var op = "max" if kind == .MAX else "imax"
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
    var kind = k.exprs.k(e)
    match kind:
        case .BVAR:
            out += "#" + String(k.exprs.ga(e))
        case .FVAR:
            out += "x" + String(k.exprs.ga(e))
        case .SORT:
            out += "Sort " + pp_level(k, k.exprs.ga(e))
        case .CONST:
            out += k.name_str(k.exprs.ga(e))
            var ls = k.const_levels(e)
            if len(ls) > 0:
                out += ".{"
                for i in range(len(ls)):
                    if i > 0:
                        out += ", "
                    out += pp_level(k, ls[i])
                out += "}"
        case .APP:
            out += "("
            _pp(k, k.exprs.app_fn(e), out, limit)
            var args = k.exprs.app_args(e)
            for i in range(len(args)):
                out += " "
                _pp(k, args[i], out, limit)
            out += ")"
        case .LAM | .PI:
            out += "(fun " if kind == .LAM else "(Π "
            out += ": "
            _pp(k, k.exprs.ga(e), out, limit)
            out += ", "
            _pp(k, k.exprs.gb(e), out, limit)
            out += ")"
        case .LET:
            out += "(let : "
            _pp(k, k.exprs.ga(e), out, limit)
            out += " := "
            _pp(k, k.exprs.gb(e), out, limit)
            out += "; "
            _pp(k, k.exprs.gc(e), out, limit)
            out += ")"
        case .NAT:
            out += nat_to_decimal(k.nat_at(k.exprs.ga(e)))
        case .STR:
            out += '"' + k.str_at(k.exprs.ga(e)) + '"'
        case .PROJ:
            _pp(k, k.exprs.gc(e), out, limit)
            out += "." + String(k.exprs.gb(e) + 1)
