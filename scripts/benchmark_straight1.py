#!/usr/bin/env python3
"""Compare simultaneous straight-germ certificates and quantified row closures."""
import argparse
import json
import math
import tempfile
from pathlib import Path

from benchmark_cad import progress, run_process
from univariate import ROOT, check

# These are benchmark fixtures, not input-dispatch recognizers.
FIXTURES = {
    'distinct': '[z-PolynomialData.constant t, z-2*PolynomialData.constant t]',
    'coalescing': '[z^2-PolynomialData.constant t]',
    'composite': '[PolynomialData.constant (t^2)*(z^2-PolynomialData.constant t), '
                 '(z-2)^2+PolynomialData.constant t, PolynomialData.constant t*z-1]',
}


def source(fixture, quantified):
    return f'''import CertifiedTopology.StraightBenchmark
open CertifiedTopology CertifiedTopology.ComputableCAD

def main : IO Unit := do
  let t : Multi ℚ 1 := Multi.coordinate 0
  let z : Poly ℚ 1 := PolynomialData.X
  StraightBenchmark.run {FIXTURES[fixture]} {str(quantified).lower()}
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('fixtures', nargs='*', choices=list(FIXTURES))
    parser.add_argument('--timeout', type=float, default=60)
    parser.add_argument('--memory', action='store_true')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error('--timeout must be positive')
    check(['lake', 'build', 'CertifiedTopology.StraightBenchmark'])
    records = []
    for fixture in args.fixtures or FIXTURES:
        for quantified in (False, True):
            with tempfile.TemporaryDirectory(prefix='straight-cad-') as directory:
                path = Path(directory) / 'Trial.lean'
                path.write_text(source(fixture, quantified))
                result, output = run_process(['lake', 'env', 'lean', '--run', str(path)],
                                             args.timeout, args.memory)
                record = {'fixture': fixture,
                          'route': 'quantified' if quantified else 'simultaneous',
                          **result, **progress(output), 'output': output}
                records.append(record)
                print(json.dumps(record), flush=True)
    if args.output:
        args.output.write_text(''.join(json.dumps(r) + '\n' for r in records))
    return int(any(r['status'] == 'error' for r in records))


if __name__ == '__main__':
    raise SystemExit(main())
