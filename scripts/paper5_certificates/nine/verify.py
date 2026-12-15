"""Reconstruct and check the nine-dimensional certificate.
Python 3.9+, C++17 and GMP. Use an output directory with space for
temporary coefficient tables. All arithmetic inequalities are exact.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tables
import energy9 as en
import complement9 as comp
import dual
import rankkernel as joint
import compress
import reduced

def reciprocal(name):
    return [F(c,10**14) for c in json.loads((here/name).read_text())]
def finish(s,p):
    U,E=en.energy(s)
    en.axes(s,p,U)
    comp.projection(U,p)
    w,G=en.functions()
    cap=F(1001,1000)
    assert en.cfg['d']==15 and len(en.cfg['dual'])==14
    ranks=dual.corrections(p,en.M,U,reciprocal('inverseU.json'),w,G,8,15,
                      en.cfg['dual'],en.g,en.mu,F(11),cap)
    inv=reciprocal('inverse.json')
    joint.positive(joint.subtract(joint.mul(E,inv),[1]),'energy reciprocal')
    hi,lo=joint.kernels(s,en.C,w,G,ranks,cap)
    print('kernel terms',len(hi),len(lo),flush=True)
    h=joint.hs(hi,lo,inv,9)
    print('squared HS bound',float(h),flush=True)
    A,B=compress.compress(hi,lo,E,9,18)
    a=F(42,100)
    t=compress.test(A,B,a)
    print('squared HS compression',float(t),'remainder',float(h-t),flush=True)
    assert h>=t>0 and h-t+a*a<=F(65,100)**2
def check(folder):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    tables.compile_helpers(folder)
    p=en.profile()
    comp.fiber()
    W=[int(x) for x in (here/'coeff_7_18.txt').read_text().split()]
    lowp=tables.orderpoly_fast(W,18,7)
    s=reduced.checked_tables(p,8,en.M,lowp,F(2366751444408642,10**15),F(3,10000))
    finish(s,p)
    print('PASS: all rational polynomial inequalities for dimension nine.')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])

