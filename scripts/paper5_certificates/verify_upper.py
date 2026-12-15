"""Rebuild the price table in a scratch directory and check it with integer arithmetic.
Python 3.9+, C++17 with __int128, OpenMP and GMP C++ bindings.
Usage: python -B verify_upper.py BUILD_DIRECTORY
"""
import sys
import os
from pathlib import Path
import subprocess

def run(args):
    print(' '.join(map(str,args)),flush=True)
    subprocess.run([str(a) for a in args],check=True)

def main(folder):
    here=Path(__file__).resolve().parent
    dst=Path(folder).resolve()
    dst.mkdir(exist_ok=True,parents=True)
    ext='.exe' if os.name=='nt' else ''
    gen=dst/('propose_upper'+ext)
    check=dst/('verify_upper'+ext)
    table=dst/'price_table.bin'
    base=[os.environ.get('CXX','g++'),'-std=c++17','-O3']
    run(base+['-ffp-contract=off','-fopenmp-simd',here/'propose_upper.cpp','-o',gen])
    run(base+['-fopenmp',here/'verify_upper.cpp','-lgmpxx','-lgmp','-o',check])
    run([gen,360,220,'-0.25765',7,'0.00002','1.09',10,table])
    run([check,360,220,257650,table])

if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Usage: python -B verify_upper.py BUILD_DIRECTORY')
    main(sys.argv[1])

