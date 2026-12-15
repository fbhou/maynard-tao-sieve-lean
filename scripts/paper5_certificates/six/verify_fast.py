"""Alternative route to the six-dimensional integral tables.
Uses the multi-index binomial identity used in dimension seven.
"""
import sys,json
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tab
import energy6,kernels6,complement6
from fractions import Fraction

def main(folder):
    if not __debug__:raise RuntimeError("Run with assertions enabled.")
    tab.compile_helpers(folder)
    energy6.cert_height()
    complement6.fiber()
    h=list(map(int,(here/'coeff_4_26.txt').read_text().split()))
    p=tab.orderpoly(h,26,4)
    s=tab.normalize(tab.all_tables(p,5,energy6.m.M))
    energy6.cert_axis(s)
    U,E=energy6.energy(s)
    energy6.functions()
    complement6.projection(U)
    inverse=[Fraction(x,10**14) for x in json.loads((here/'inverse.json').read_text())]
    kernels6.check(s,E,inverse)
    print("PASS: fast verification in dimension six.")
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify_fast.py BUILD_DIRECTORY')
    main(sys.argv[1])

