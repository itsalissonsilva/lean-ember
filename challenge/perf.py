"""perf.py REFERENCE_DIR PROBLEM N...: a Lean file with the theorem `Submission.impl N = value` for each N, checked by the kernel alone."""
import sys
sys.path.insert(0, sys.argv[1]); p = sys.argv[2]
import reference_answers as r
if hasattr(sys, "set_int_max_str_digits"): sys.set_int_max_str_digits(0)
f = getattr(r, p + "_reference")
print("""import Submission
import Lean
set_option maxRecDepth 4000000
set_option maxHeartbeats 0
open Lean Meta""")
for i, n in enumerate(map(int, sys.argv[3:])):
    v = f(n >> 32, n & 0xFFFFFFFF) if p == "keccak256" else f(n)
    rhs = f"mkRawNatLit {v}" if p != "tau" else f"mkApp (mkConst ``Int.ofNat) (mkRawNatLit {v})" if v >= 0 else f"mkApp (mkConst ``Int.negSucc) (mkRawNatLit {-v-1})"
    print(f"""run_meta do
  let rhs := {rhs}
  let type ← mkEq (mkApp (mkConst ``Submission.impl) (mkRawNatLit {n})) rhs
  let value ← mkEqRefl rhs
  let decl := Declaration.thmDecl {{ name := `case{i}, levelParams := [], type, value }}
  let start ← IO.monoMsNow
  match (← getEnv).addDeclCore 0 4000000 decl none with
  | .ok env => setEnv env; IO.println s!"case{i}: official kernel {{(← IO.monoMsNow) - start}} ms"
  | .error e => throwError e.toMessageData {{}}""")
