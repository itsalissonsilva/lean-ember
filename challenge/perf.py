"""perf.py THEOREM N...: a Lean file with the theorem `Submission.impl N = value` for each N, checked by the kernel alone."""
import sys
print("""import Submission
import Lean
set_option maxRecDepth 4000000
set_option maxHeartbeats 0
open Lean Meta
class Lit (a : Type) where lit : a → Expr
instance : Lit Nat := ⟨fun n => mkRawNatLit n⟩
instance : Lit Int := ⟨fun | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)⟩""")
for i, n in enumerate(sys.argv[1:]):
    print(f"""run_meta do
  let rhs := Lit.lit (Submission.impl {n})
  let type ← mkEq (mkApp (mkConst ``Submission.impl) (mkRawNatLit {n})) rhs
  let value ← mkEqRefl rhs
  let start ← IO.monoMsNow
  addDecl (.thmDecl {{ name := `case{i}, levelParams := [], type, value }})
  logInfo m!"case{i}: official kernel {{(← IO.monoMsNow) - start}} ms\"""")
