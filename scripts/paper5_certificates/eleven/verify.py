"""Reconstruct and check the eleven-dimensional certificate.
Python 3.9+, C++17 and GMP. Use an output directory with space for
temporary coefficient tables. All arithmetic inequalities are exact.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tables
import energy11 as en
import complement11 as comp
import dual
import rankkernel as joint
import compress
import reduced
import subprocess,os

def reciprocal(name):
    return [F(c,10**18) for c in json.loads((here/name).read_text())]
def finish(s,p):
    U,E=en.energy(s)
    en.axes(s,p,U)
    en.radial_mass(p,U)
    comp.projection(p)
    w,G=en.functions(U)
    cap=F(1001,1000)
    assert en.cfg['d']==16 and len(en.cfg['dual'])==18
    ranks=dual.corrections(p,en.M,U,reciprocal('inverseU.json'),w,G,10,16,
                      en.cfg['dual'],en.g,en.mu,F(3),cap)
    inv=reciprocal('inverse.json')
    joint.positive(joint.subtract(joint.mul(E,inv),[1]),'energy reciprocal')
    hi,lo=joint.kernels(s,en.C,w,G,ranks,cap)
    print('kernel terms',len(hi),len(lo),flush=True)
    h=joint.hs(hi,lo,inv,11)
    print('squared HS bound',float(h),flush=True)
    A,B=compress.compress(hi,lo,E,11,24)
    a=F(49,100)
    t=compress.test(A,B,a)
    print('squared HS compression',float(t),'remainder',float(h-t),flush=True)
    assert h>=t>0 and h-t+a*a<=F(63,100)**2
def check(folder):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    tables.compile_helpers(folder,width=10)
    sq=Path(folder).resolve()/('polygram.exe' if os.name=='nt' else 'polygram')
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                    str(here.parent/'integrals'/'polygram.cpp'),'-lgmpxx','-lgmp','-o',str(sq)],check=True)
    os.environ['SQ1']=str(sq)
    p=en.profile()
    comp.fibers();comp.scalar()
    W=[int(x) for x in (here/'coeff_9_22.txt').read_text().split()]
    lowp=tables.orderpoly_fast(W,22,9)
    s=reduced.checked_tables(p,10,en.M,lowp,F(2545476811102628,10**15),F(3,10000))
    finish(s,p)
    print('PASS: all rational polynomial inequalities for dimension eleven.')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])
