"""Exact section and finite-rank estimates for the eight-dimensional threshold."""
import sys,json
from pathlib import Path
from fractions import Fraction as F
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tables
import energy8 as en
import complement8 as comp
import dual
import rankkernel as joint
def reciprocal(name):
    return [F(c,10**14) for c in json.loads((here/name).read_text())]
def finish(s,p):
    U,E=en.energy(s)
    en.axes(s,p,U)
    comp.projection(U,p)
    w,G=en.functions()
    cap=F(102,100)
    assert en.cfg['d']==10 and len(en.cfg['dual'])==7
    ranks=dual.corrections(p,en.M,U,reciprocal('inverseU.json'),w,G,7,10,
                      en.cfg['dual'],en.g,en.mu,F(5),cap)
    joint.check(s,E,reciprocal('inverse.json'),en.C,w,G,ranks,cap,F(4,5))
def check(folder):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    tables.compile_helpers(folder)
    p=en.profile()
    comp.fiber()
    s=tables.normalize(tables.all_tables(p,7,en.M))
    finish(s,p)
    print('PASS: all rational polynomial inequalities for dimension eight.')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])

