"""Regression checks for timeout reporting and paired straight-stack fixtures."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import benchmark_straight as benchmark


class StraightBenchmarkTests(unittest.TestCase):
    def test_timeout_preserves_last_completed_and_active_stage(self):
        program = """
import time
print('{"event":"start","stage":"lifting"}', flush=True)
print('{"event":"complete","stage":"lifting","milliseconds":17}', flush=True)
print('{"event":"start","stage":"quantified_closure"}', flush=True)
time.sleep(60)
"""
        memory = Path('/proc/self/stat').is_file()
        result = benchmark.measure([sys.executable, '-c', program], 0.5, memory)
        self.assertEqual(result['status'], 'timeout')
        self.assertEqual(result['stage_ms'], {'lifting': 17})
        self.assertEqual(result['last_completed_stage'], 'lifting')
        self.assertEqual(result['active_stage'], 'quantified_closure')
        if memory:
            self.assertGreater(result['peak_rss_kib'], 0)

    def test_pairs_use_identical_inputs_and_surface_checker_failures(self):
        drivers = []

        def run(command, timeout, memory):
            drivers.append(Path(command[-2]).read_text())
            if command[-1] == 'quantified':
                return {'status': 'timeout', 'last_completed_stage': 'lifting'}
            return {'status': 'complete', 'last_completed_stage': 'production'}

        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / 'report.jsonl'
            with patch.object(benchmark.subprocess, 'run'), patch.object(benchmark, 'measure', run), (
                patch.object(sys, 'argv', ['benchmark_straight.py', '--output', str(path)])
            ):
                self.assertEqual(benchmark.main(), 1)
            rows = [json.loads(line) for line in path.read_text().splitlines()]
        self.assertEqual(len(rows), 6)
        for i, fixture in enumerate(benchmark.FIXTURES):
            first, second = rows[2*i:2*i+2]
            self.assertEqual((first['fixture'], second['fixture']), (fixture, fixture))
            self.assertEqual((first['route'], second['route']), ('simultaneous', 'quantified'))
            self.assertEqual((first['status'], second['status']), ('incomplete', 'timeout'))
            self.assertEqual(drivers[2*i], drivers[2*i+1])


if __name__ == '__main__':
    unittest.main()
