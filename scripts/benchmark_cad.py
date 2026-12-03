#!/usr/bin/env python3
"""Measure general CAD stages and normal dispatch; retain progress on timeout."""
import argparse
import json
import math
import os
import signal
import subprocess
import sys
import threading
import tempfile
import time
from fractions import Fraction
from pathlib import Path

from intersection import computed_definitions, computed_source, read_algebraic
from univariate import ROOT, check


def process_tree_rss(pid):
    """Linux RSS snapshot including Lake's descendants; tolerate process exits."""
    pending, seen, total = [pid], set(), 0
    page_size = os.sysconf('SC_PAGE_SIZE')
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        try:
            total += int(Path(f'/proc/{current}/statm').read_text().split()[1]) * page_size
            children = Path(f'/proc/{current}/task/{current}/children').read_text()
            pending.extend(map(int, children.split()))
        except (OSError, IndexError, ValueError):
            continue
    return total


def run_process(command, timeout, measure_memory=False):
    start = time.monotonic()
    with subprocess.Popen(command, cwd=ROOT, start_new_session=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as process:
        timed_out = False
        peak_rss = [0]
        stop_sampling = threading.Event()
        def sample_memory():
            while not stop_sampling.is_set():
                peak_rss[0] = max(peak_rss[0], process_tree_rss(process.pid))
                stop_sampling.wait(0.02)
        monitor = None
        if measure_memory and Path('/proc/self/statm').exists():
            monitor = threading.Thread(target=sample_memory, daemon=True)
            monitor.start()
        try:
            output, _ = process.communicate(timeout=timeout)
        except (subprocess.TimeoutExpired, KeyboardInterrupt) as error:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            output, _ = process.communicate()
            if isinstance(error, KeyboardInterrupt):
                raise
            timed_out = True
        finally:
            stop_sampling.set()
            if monitor is not None:
                monitor.join()
    result = {'status': 'timeout' if timed_out else ('complete' if process.returncode == 0 else 'error'),
            'seconds': time.monotonic() - start, 'returncode': process.returncode}
    if measure_memory:
        result['peak_rss_bytes_sampled'] = peak_rss[0] or None
        result['rss_sample_period_seconds'] = 0.02
    return result, output


def progress(output):
    events = []
    batch_available = None
    batch_sources = None
    for line in output.splitlines():
        if line.startswith("geometric batch: "):
            batch_available = line.removeprefix("geometric batch: ") == "true"
        if line.startswith("geometric sources: "):
            batch_sources = int(line.removeprefix("geometric sources: "))
        try:
            value = json.loads(line)
        except ValueError:
            continue
        if isinstance(value, dict) and value.get('event') in ('start', 'complete'):
            events.append(value)
    completed = [e['stage'] for e in events if e['event'] == 'complete']
    return {'boundary_batch_available': batch_available,
            'boundary_batch_sources': batch_sources,
            'last_completed_stage': completed[-1] if completed else None,
            'active_stage': events[-1]['stage'] if events and events[-1]['event'] == 'start' else None,
            'stages': [e for e in events if e['event'] == 'complete']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path)
    parser.add_argument('--timeout', type=float, default=60, help='seconds per process')
    parser.add_argument('--pairwise', action='store_true', help='benchmark the original pairwise raw overlap')
    parser.add_argument('--memory', action='store_true', help='sample process-tree RSS every 20 ms')
    parser.add_argument('--output', type=Path, help='write machine-readable JSONL results')
    args = parser.parse_args()
    if not math.isfinite(args.timeout) or args.timeout <= 0:
        parser.error('--timeout must be positive')
    check(['lake', 'build', 'CertifiedTopology.CADBenchmark'])
    failed = False
    records = []
    for path in args.inputs:
        try:
            raw = json.loads(path.read_text(), parse_float=Fraction)
            if not isinstance(raw, list) or len(raw) != 2:
                raise ValueError('expected two equations')
            roots = []
            terms = [read_algebraic(p, roots) for p in raw]
        except (OSError, ValueError, ZeroDivisionError) as error:
            parser.error(f'{path}: {error}')
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            source = tmp / 'CADBenchmark.lean'
            source.write_text('''import CertifiedTopology.CADBenchmark
open CertifiedTopology CertifiedTopology.ComputedInput
open CertifiedTopology.ExecutableIsolation CertifiedTopology.CylindricalData
''' + computed_definitions(terms, roots) + '''
def main : IO Unit :=
  match coefficients rootSpecs with
  | none => throw (IO.userError "invalid algebraic coefficient")
  | some pt => CADBenchmark.run pt.model (sparse pt input0) (sparse pt input1)
'''.rstrip() + (' true' if args.pairwise else ' false') + '\n')
            result, output = run_process(['lake', 'env', 'lean', '--run', str(source)], args.timeout, args.memory)
            result.update(progress(output))
            # Kernel replay is measured separately; it is not a runtime Bool check.
            certificate = tmp / 'Certificate.lean'
            certificate.write_text(computed_source(terms, roots, refine=True))
            replay, replay_output = run_process(['lake', 'env', 'lean', str(certificate)], args.timeout, args.memory)
            result['certificate_checking'] = replay
            result.update(input=str(path), mode='forced_cad', timeout_seconds=args.timeout,
                          variant='pairwise' if args.pairwise else 'boundary_labels')
            if result['status'] == 'error':
                result['diagnostic'] = output[-4000:]
            if replay['status'] == 'error':
                result['certificate_diagnostic'] = replay_output[-4000:]
            records.append(result)
            print(json.dumps(result), flush=True)
            normal_certificate = tmp / 'Dispatch.lean'
            normal, output = run_process([sys.executable, str(ROOT / 'scripts/intersection.py'),
                str(path.resolve()), '--stratify', '--lean', str(normal_certificate)], args.timeout, args.memory)
            normal.update(input=str(path), mode='dispatch', timeout_seconds=args.timeout, last_completed_stage=None,
                          active_stage='dispatch' if normal['status'] == 'timeout' else None)
            if normal['status'] == 'complete':
                report = json.loads(output)
                normal.update(route=report['route'], last_completed_stage='dispatch')
                replay, _ = run_process(['lake', 'env', 'lean', str(normal_certificate)], args.timeout, args.memory)
                normal['certificate_checking'] = replay
            elif normal['status'] == 'error':
                normal['diagnostic'] = output[-4000:]
            records.append(normal)
            print(json.dumps(normal), flush=True)
        failed |= any(r['status'] != 'complete' or
                      r.get('certificate_checking', {}).get('status', 'complete') != 'complete'
                      for r in records[-2:])
        if args.output:
            args.output.write_text(''.join(json.dumps(r) + '\n' for r in records))
    return int(failed)


if __name__ == '__main__':
    raise SystemExit(main())
