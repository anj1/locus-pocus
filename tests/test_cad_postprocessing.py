"""Check batched geometry against the original solver on an identical lift."""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
from benchmark_cad import progress, run_process
from intersection import computed_definitions, computed_source


class CADPostprocessingTests(unittest.TestCase):
    def test_timeout_progress(self):
        output = '\n'.join([
            '{"event":"start","stage":"lifting"}',
            '{"event":"complete","stage":"lifting","milliseconds":12}',
            '{"event":"start","stage":"raw_overlap"}',
        ])
        self.assertIsNone(progress(output)['boundary_batch_available'])
        self.assertTrue(progress(output + '\ngeometric batch: true')['boundary_batch_available'])
        self.assertEqual(progress(output)['last_completed_stage'], 'lifting')
        self.assertEqual(progress(output)['active_stage'], 'raw_overlap')
        self.assertIsNone(progress('{"event":"start","stage":"lifting"}')['last_completed_stage'])

    def test_timeout_keeps_output(self):
        result, output = run_process([sys.executable, '-c',
            'import time; print("lifting", flush=True); time.sleep(10)'], 0.2)
        self.assertEqual(result['status'], 'timeout')
        self.assertIn('lifting', output)

    def test_shared_definitions(self):
        equations = [[], []]
        self.assertIn(computed_definitions(equations, []), computed_source(equations, []))

    def test_germ_certificates_and_corruption(self):
        subprocess.run(['lake', 'build', 'CertifiedTopology.GermRootCount',
                        'CertifiedTopology.StraightBoundaryLabels', 'CertifiedTopology.NestedGermSign',
                        'CertifiedTopology.ShellTrace'],
                       cwd=ROOT, check=True, capture_output=True, text=True)
        checked = subprocess.run(['lake', 'env', 'lean', '--run', 'tests/GermCertificates.lean'],
                                 cwd=ROOT, check=True, capture_output=True, text=True, timeout=60)
        for message in ('distinct infinitesimal root ranks certified',
                        'missing-endpoint rejection certified', 'wrong-root-count rejection certified',
                        'isolated-direction omission rejected', 'shared endpoint boundary partition certified',
                        'nested infinitesimal scale signs certified'):
            self.assertIn(message, checked.stdout)

    def test_identical_lift_and_assembly_cache(self):
        subprocess.run(['lake', 'build', 'CertifiedTopology.ComputedInput'], cwd=ROOT,
                       check=True, capture_output=True, text=True)
        checked = subprocess.run(['lake', 'env', 'lean', 'tests/CADBoundaryLabels.lean'],
                                 cwd=ROOT, check=True, capture_output=True, text=True, timeout=120)
        self.assertIn('9 assembly decisions bypass containment', checked.stdout)

    def test_shell_projection_candidates(self):
        subprocess.run(['lake', 'build', 'CertifiedTopology.ShellProjection'], cwd=ROOT,
                       check=True, capture_output=True, text=True)
        for mode in ([], ['linear']):
            checked = subprocess.run(['lake', 'env', 'lean', '--run',
                                      'tests/ShellProjection.lean', '2', *mode], cwd=ROOT,
                                     check=True, capture_output=True, text=True, timeout=60)
            self.assertIn('shell projection candidate fixture checked', checked.stdout)
