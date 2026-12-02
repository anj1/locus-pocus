#!/usr/bin/env python3
"""Compare simultaneous and quantified endpoint traces for the same lifted stacks."""
import argparse
from contextlib import nullcontext
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = {
    'distinct': '[z - t, z - (t + 1)]',
    'coalescing': '[(z - t) * (z - 2*t)]',
    'composite': '[t^2 * (z^2 - t), (z - 2)^2 + t, t*z - 1]',
}
DRIVER = """import CertifiedTopology.StraightBenchmark

open CertifiedTopology CertifiedTopology.CylindricalData CertifiedTopology.ComputableCAD

def main (args : List String) : IO Unit := do
  let z : Poly ℚ 1 := PolynomialData.X
  let t : Poly ℚ 1 := PolynomialData.constant (Multi.coordinate 0)
  StraightBenchmark.run FIXTURE (args == ["quantified"])
"""


def group_rss_kib(group):
    """Sample resident pages of the benchmark process group using Linux procfs."""
    pages = 0
    for path in Path('/proc').glob('[0-9]*/stat'):
        try:
            # comm is parenthesized and may itself contain a space or closing paren.
            fields = path.read_bytes().rsplit(b')', 1)[1].split()
        except (FileNotFoundError, ProcessLookupError, PermissionError):
            continue
        if int(fields[2]) == group:
            pages += int(fields[21])
    return pages * os.sysconf('SC_PAGE_SIZE') // 1024


def read_stages(lines):
    stages = {}
    last = active = None
    details = []
    for line in lines:
        line = line.strip()
        if not line:
            continue
        try:
            event = json.loads(line)
        except ValueError:
            event = None
        if isinstance(event, dict) and event.get('event') == 'start':
            active = event['stage']
        elif isinstance(event, dict) and event.get('event') == 'complete':
            last = event['stage']
            stages[last] = event['milliseconds']
            active = None
        else:
            details.append(line)
    return dict(stage_ms=stages, last_completed_stage=last, active_stage=active, details=details)


def measure(command, timeout, memory):
    started = time.monotonic()
    deadline = started + timeout
    peak = 0
    timed_out = False
    with tempfile.TemporaryFile(mode='w+', encoding='utf-8', errors='replace') as log:
        with subprocess.Popen(command, cwd=ROOT, stdout=log, stderr=subprocess.STDOUT,
                              start_new_session=True) as child:
            try:
                while child.poll() is None:
                    if memory:
                        peak = max(peak, group_rss_kib(child.pid))
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        timed_out = True
                        break
                    try:
                        child.wait(timeout=min(0.02, remaining) if memory else remaining)
                    except subprocess.TimeoutExpired:
                        pass
            finally:
                if child.poll() is None:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    child.wait()
        elapsed = round((time.monotonic() - started) * 1000)
        log.seek(0)
        result = read_stages(log)
    status = 'complete'
    if timed_out:
        status = 'timeout'
    elif child.returncode:
        status = 'error'
    result.update(wall_ms=elapsed, returncode=child.returncode, status=status)
    if memory:
        result['peak_rss_kib'] = peak
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--timeout', type=float, default=60, help='seconds per fixture and route')
    parser.add_argument('--memory', action='store_true', help='sample process-group RSS on Linux')
    parser.add_argument('--output', type=Path, help='JSONL output path (default: stdout)')
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error('--timeout must be finite and positive')
    if args.memory and not Path('/proc/self/stat').is_file():
        parser.error('--memory requires Linux procfs')

    # Build once, outside both routes' time budgets. Preserve stdout as JSONL.
    subprocess.run(['lake', 'build', 'CertifiedTopology.StraightBenchmark'], cwd=ROOT,
                   stdout=sys.stderr, check=True)
    failed = False
    with tempfile.TemporaryDirectory() as tmp, (
        args.output.open('w') if args.output else nullcontext(sys.stdout)
    ) as output:
        driver = Path(tmp) / 'StraightTrial.lean'
        for fixture, expression in FIXTURES.items():
            driver.write_text(DRIVER.replace('FIXTURE', expression), encoding='utf-8')
            for route in ('simultaneous', 'quantified'):
                command = ['lake', 'env', 'lean', '--run', str(driver), route]
                result = measure(command, args.timeout, args.memory)
                final_stage = 'checking' if route == 'simultaneous' else 'quantified_closure'
                if result['status'] == 'complete' and result['last_completed_stage'] != final_stage:
                    result['status'] = 'incomplete'
                failed |= result['status'] in ('error', 'incomplete')
                print(json.dumps({'fixture': fixture, 'route': route, **result}), file=output, flush=True)
    return int(failed)


if __name__ == '__main__':
    sys.exit(main())
