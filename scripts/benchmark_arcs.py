#!/usr/bin/env python3
"""Compare checked algebraic-arc stack specialization with quantified closure."""
import argparse
from contextlib import nullcontext
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile

from benchmark_straight import ROOT, measure

# Fixed benchmark data; these expressions do not participate in input planning.
FIXTURES = {
    'cusp': '[y^2-x^3,x*z-y]',
    'branch_limits': '[y^2-x^2,x*z-y]',
    'escape': '[y^2-x,x*z-1]',
    'composite': '[y^2-x^3,z^2-x,(z-2)^2+x,x*z-1]',
}
DRIVER = '''import CertifiedTopology.CADArcBenchmark
open CertifiedTopology CertifiedTopology.ExecutableIsolation CertifiedTopology.ComputableCAD

def main (args : List String) : IO Unit := do
  let some endpoint := ComputedInput.selectRoot RealModel.rational ⟨[0,1],0⟩
    | throw (IO.userError "missing endpoint")
  let x := Multi.coordinate (0 : Fin 3)
  let y := Multi.coordinate (1 : Fin 3)
  let z := Multi.coordinate (2 : Fin 3)
  CADArcBenchmark.run FIXTURE endpoint (fun b =>
    b.code.dimension == 1 && 0 < b.sample.point 0 && 0 < b.sample.point 1)
    (args.contains "quantified")
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures', nargs='*', help='fixture names (default: all)')
    parser.add_argument('--timeout', type=float, default=60)
    parser.add_argument('--memory', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error('--timeout must be finite and positive')
    selected = args.fixtures or list(FIXTURES)
    if any(name not in FIXTURES for name in selected):
        parser.error('unknown fixture; choose ' + ', '.join(FIXTURES))
    subprocess.run(['lake', 'build', 'CertifiedTopology.CADArcBenchmark'], cwd=ROOT,
                   stdout=sys.stderr, check=True)
    failed = False
    with tempfile.TemporaryDirectory(prefix='cad-arc-') as temporary, (
        args.output.open('w') if args.output else nullcontext(sys.stdout)
    ) as output:
        driver = Path(temporary) / 'ArcTrial.lean'
        for name in selected:
            driver.write_text(DRIVER.replace('FIXTURE', FIXTURES[name]))
            for route in ('simultaneous', 'quantified'):
                result = measure(['lake', 'env', 'lean', '--run', str(driver), route],
                                 args.timeout, args.memory)
                final_stage = 'checking' if route == 'simultaneous' else 'quantified_closure'
                if result['status'] == 'complete' and result['last_completed_stage'] != final_stage:
                    result['status'] = 'incomplete'
                failed |= result['status'] in ('error', 'incomplete')
                print(json.dumps({'fixture': name, 'route': route, **result}), file=output, flush=True)
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
