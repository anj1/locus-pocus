"""Kernel-checked algebraic-arc production and public CAD integration."""
from pathlib import Path
import subprocess
import unittest

ROOT = Path(__file__).resolve().parents[1]


class AlgebraicArcTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        subprocess.run(['lake', 'build', 'CertifiedTopology.ComputedInput'], cwd=ROOT,
                       check=True, capture_output=True, text=True)

    def run_lean(self, name, timeout=180):
        return subprocess.run(['lake', 'env', 'lean', '--run', 'tests/' + name], cwd=ROOT,
                              check=True, capture_output=True, text=True, timeout=timeout).stdout

    def test_elimination_and_nullified_components(self):
        self.assertIn('checked curved-arc eliminants', self.run_lean('AlgebraicArcElimination.lean'))

    def test_one_sided_branch_counts_and_corruption(self):
        output = self.run_lean('CADArcCertificates.lean')
        self.assertEqual(output.count('curved branch counts and corruption checks passed'), 6)

    def test_public_curved_and_vertical_dispatch(self):
        output = self.run_lean('CADArcDispatch.lean')
        self.assertEqual(output.count('automatic algebraic-arc closures and components checked'), 2)

    def test_nested_algebraic_vertical_endpoint(self):
        output = self.run_lean('VerticalCertificates.lean')
        self.assertIn('nested algebraic vertical endpoint and corruption checks passed', output)

    def test_existing_straight_dispatch(self):
        output = self.run_lean('StraightDispatch.lean')
        self.assertIn('Straight traces through a fixed third-coordinate section checked', output)


if __name__ == '__main__':
    unittest.main()
