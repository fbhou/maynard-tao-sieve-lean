"""Recompute the six-dimensional comparison with rational arithmetic.
Only the printed diagnostics are rounded. Use Python 3.9+ without -O,
a C++17 compiler with GMP and the adjacent five/ helper sources.
"""
import os
import sys
import json
import subprocess
from fractions import Fraction
from pathlib import Path
import moments
import energy6
import complement6
import kernels6

def check(work):
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    root=Path(__file__).resolve().parent
    work=Path(work).resolve()
    work.mkdir(exist_ok=True,parents=True)
    for name,source in [('pair',root/'axis.cpp'),('square',root.parent/'five'/'square.cpp')]:
        path=work/('six_'+name+('.exe' if os.name=='nt' else ''))
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3',
            str(source),'-lgmpxx','-lgmp','-o',str(path)],check=True)
        os.environ[name.upper()+'_EXE']=str(path)
    energy6.cert_height()
    complement6.fiber()
    print('Computing polynomial moments ...',flush=True)
    s=moments.normalize(moments.all_tables())
    energy6.cert_axis(s)
    U,E=energy6.energy(s)
    energy6.functions()
    complement6.projection(U)
    inv=[Fraction(x,10**14) for x in json.loads((root/'inverse.json').read_text())]
    kernels6.check(s,E,inv)
    print('PASS: all rational polynomial inequalities for dimension six.')

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify.py BUILD_DIRECTORY')
    check(sys.argv[1])

