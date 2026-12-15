"""Reconstruct and check the thirteen-dimensional certificate.
Python 3.9+, C++17 and GMP. Use an output directory with space for
temporary coefficient tables. All arithmetic inequalities are exact.
"""
from pathlib import Path
import sys,json
from fractions import Fraction as F
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'integrals'))
import factorial as tables
import energy13 as en
import fiber13 as comp
import angle13
import dual
import rankkernel as joint
import compress
import fast13,orbits
import subprocess,os

def reciprocal(name):
    return [F(c,10**21) for c in json.loads((here/name).read_text())]
def finish(s,p,lowp):
    U,E=en.energy(s)
    en.axes(s,p,U)
    en.radial_mass(p,U)
    angle13.go(p,lowp)
    w,G=en.functions(U)
    cap=F(1001,1000)
    assert en.cfg['d']==15 and len(en.cfg['dual'])==16
    ranks=dual.corrections(p,en.M,U,reciprocal('inverseU.json'),w,G,12,15,
                      en.cfg['dual'],en.g,en.mu,F(3),cap,projection_error=F(2,10**11))
    inv=reciprocal('inverse.json')
    joint.positive(joint.subtract(joint.mul(E,inv),[1]),'energy reciprocal')
    hi,lo=joint.kernels(s,en.C,w,G,ranks,cap)
    print('kernel terms',len(hi),len(lo),flush=True)
    h=joint.hs(hi,lo,inv,13)
    print('squared HS bound',float(h),flush=True)
    A,B=compress.compress(hi,lo,E,13,32)
    a=F(53,100)
    t=compress.test(A,B,a)
    print('squared HS compression',float(t),'remainder',float(h-t),flush=True)
    assert h>=t>0 and h-t+a*a<=F(68,100)**2
def check(folder):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    target=Path(folder).resolve()
    target.mkdir(parents=True,exist_ok=True)
    pair=target/('pair13.exe' if os.name=='nt' else 'pair13')
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17','-fopenmp',
                    str(here/'contract13.cpp'),'-lgmpxx','-lgmp','-o',str(pair)],check=True)
    os.environ['PAIR_EXE']=str(pair)
    fast13.install()
    sq=Path(folder).resolve()/('polygram.exe' if os.name=='nt' else 'polygram')
    subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++17',
                    str(here.parent/'integrals'/'polygram.cpp'),'-lgmpxx','-lgmp','-o',str(sq)],check=True)
    os.environ['SQ1']=str(sq)
    p=en.profile()
    comp.fibers()
    W=[int(x) for x in (here/'coeff_11_26.txt').read_text().split()]
    lowp=tables.orderpoly_fast(W,26,11)
    s=orbits.checked_tables(p,12,en.M,lowp,F(2694882321155948,10**15),F(1,4000))
    finish(s,p,lowp)
    print('PASS: all rational polynomial inequalities for dimension thirteen.')
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])
