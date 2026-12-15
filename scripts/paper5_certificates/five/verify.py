"""Exact finite checks for the five-dimensional comparison.
Python 3.9+ and a C++17 compiler with GMP C++ bindings. Uses no saved
integral tables. Only decimal diagnostics in the transcript are rounded.
"""
import sys
import os
import subprocess
from pathlib import Path
import areas, scalar, complement, kernels
from fractions import Fraction

def check(work):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    root=Path(__file__).resolve().parent
    work=Path(work).resolve()
    work.mkdir(exist_ok=True,parents=True)
    for name in ('pair','square'):
        path=work/(name+('.exe' if os.name=='nt' else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',
            str(root/(name+'.cpp')),'-lgmpxx','-lgmp','-o',str(path)],check=True)
        os.environ[name.upper()+'_EXE']=str(path)
    scalar.certify_profile()
    scalar.functions()
    complement.fiber()
    print('Computing polynomial moments ...',flush=True)
    s=scalar.loadraw(areas.make())
    U,E=scalar.energy(s)
    complement.projection(U)
    inv=[Fraction(x,10**10) for x in scalar.json.loads((root/'inverse.json').read_text())]
    kernels.check(s,E,inv)
    print('PASS: all rational polynomial inequalities for dimension five.')

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])

