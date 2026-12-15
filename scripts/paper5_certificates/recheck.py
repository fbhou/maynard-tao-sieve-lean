"""Run any selection of the certificate checks in independent processes.

  python -B recheck.py E:/Temp/xor-open-recheck lower upper
  python -B recheck.py E:/Temp/xor-open-recheck 5 6 7 8 9 10 11 12 13
  python -B recheck.py E:/Temp/xor-open-recheck all

Use a separate scratch directory. No precomputed integral table is required.
Each transcript is also written into the scratch directory.
"""
from pathlib import Path
import argparse
import os
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
DIMS = dict(zip(map(str, range(5, 14)), "five six seven eight nine ten eleven twelve thirteen".split()))
SUITE = ['lower', 'upper', *DIMS]


def run(build, key):
    stage = build / key
    stage.mkdir(exist_ok=True)
    if key in ('lower', 'upper'):
        directory = ROOT
        script = 'verify_' + key + '.py'
    else:
        directory = ROOT / DIMS[key]
        script = 'verify.py'
    command = [sys.executable, '-u', '-B', script]
    if key != 'lower':
        command.append(str(stage))
    env = dict(os.environ, TEMP=str(stage), TMP=str(stage), TMPDIR=str(stage), PYTHONUTF8='1')
    env.pop('PYTHONOPTIMIZE', None)
    env.pop('PYTHONPATH', None)
    env.setdefault('OMP_NUM_THREADS', '3')
    env.setdefault('PYTHONINTMAXSTRDIGITS', '15000')
    print('Starting', key, 'in', directory, flush=True)
    t = time.monotonic()
    with (stage / 'run.log').open('w', encoding='utf-8') as log:
        with subprocess.Popen(command, cwd=directory, env=env,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                              encoding='utf-8', errors='replace') as p:
            for line in p.stdout:
                print(line, end='', flush=True)
                log.write(line)
                log.flush()
            ret = p.wait()
    if ret:
        raise subprocess.CalledProcessError(ret, command)
    print('Completed', key, 'in %.1f seconds' % (time.monotonic() - t), flush=True)


def main():
    from performance import pin
    pin()
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('checks', nargs='+', choices=SUITE + ['all'])
    opt = parser.parse_args()
    build = opt.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    keys = SUITE if 'all' in opt.checks else sorted(set(opt.checks), key=SUITE.index)
    for key in keys:
        run(build, key)
    print('All selected certificate programs completed.', flush=True)


if __name__ == '__main__':
    main()
