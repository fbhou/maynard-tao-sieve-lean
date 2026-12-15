"""Rebuild all rational computations for the dimension-seven threshold.
Python 3.9 or later, C++17 with GMP, adjacent integrals/ and five/ required.
"""
import sys,json
from pathlib import Path
from fractions import Fraction
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tables
import energy7,complement7,kernels7

def check(folder):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    tables.compile_helpers(folder)
    p=energy7.profile()
    energy7.functions()
    complement7.fiber()
    s=tables.normalize(tables.all_tables(p,6,energy7.M))
    U,E=energy7.energy(s)
    energy7.axes(s,p,U)
    complement7.projection(U,p)
    inv=[Fraction(c,10**14) for c in json.loads((here/'inverse.json').read_text())]
    kernels7.check(s,E,inv)
    print('PASS: all rational polynomial inequalities for dimension seven.')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])

