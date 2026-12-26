"""Offline regression tests. Run python3 -IB test_exact.py from this folder."""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction as F
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check import sources
from exact import LABELS, Model, compare, conditional_law, enumerate_counts, error_law, interior


class Checks(unittest.TestCase):
    def test_all_labels(self) -> None:
        pair = compare(*interior())
        sources(pair)
        self.assertEqual(len(set(LABELS)), 32)
        self.assertEqual(LABELS[1], (1, -1, -1, -1, -1))
        self.assertEqual(pair[0].probabilities()[1], F(1571874471, 370136032000))

    def test_timing(self) -> None:
        a, b = interior()
        with self.assertRaisesRegex(ValueError, "unequal labelled laws"):
            compare(a, replace(b, early=(b.early[0] / 2, b.early[1])))
        with self.assertRaisesRegex(ValueError, "strict switch, copy and timing"):
            compare(a, replace(b, early=(b.early[0], F(1))))

    def test_uncoupling_preserves_gains_but_changes_cells(self) -> None:
        a, b = interior()
        changed = replace(b, errors=error_law(*b.gains, F(1)))
        self.assertEqual(changed.gains, b.gains)
        self.assertTrue(changed.independent)
        x = enumerate_counts(a).probabilities()
        y = enumerate_counts(changed).probabilities()
        distance = sum(abs(p-q) for p, q in zip(x, y, strict=True)) / 2
        self.assertEqual(distance, F(34977327, 152020156000))

    def test_calibration_requires_nonzero_product_moment(self) -> None:
        # Page 18's specialization with only the multiplier replaced by zero.
        base = Model((F(1, 2), F(1, 3), F(2, 3)), (F(1, 5), F(1, 4)),
                     (F(1, 3), F(1, 2)), error_law(F(1, 3), F(1, 3), F(0)))
        gain = Model((F(3, 5), F(5, 13), F(3, 5)), (F(2, 15), F(7, 32)),
                     (F(1, 3), F(4, 9)), error_law(F(1, 3), F(3, 10), F(0)))
        copy = Model((F(3, 5), F(5, 18), F(45, 59)), (F(1, 5), F(5, 64)),
                     (F(6, 19), F(8, 15)), error_law(F(38, 117), F(5, 14), F(0)))
        self.assertEqual((base.gains[0], base.early[0]), (gain.gains[0], gain.early[0]))
        self.assertEqual(base.copies[0], copy.copies[0])
        self.assertNotEqual(base.switches[0], gain.switches[0])
        self.assertNotEqual(base.switches[0], copy.switches[0])
        expected = conditional_law(base)
        for model in (base, gain, copy):
            model.validate()
            self.assertEqual(model.multiplier, 0)
            self.assertEqual(enumerate_counts(model).probabilities(), expected)
            self.assertEqual(conditional_law(model), expected)

    def test_bad_error_mass(self) -> None:
        a, b = interior()
        with self.assertRaisesRegex(ValueError, "joint error law"):
            compare(a, replace(b, errors=(F(1),)*4))

    def test_optimized_checker_rejects_corruption(self) -> None:
        with TemporaryDirectory() as tmp:
            folder = Path(tmp)
            for name in ("check.py", "exact.py", "Collision.lean", "Counts.lean",
                         "Audit.lean", "lean-toolchain"):
                shutil.copyfile(HERE / name, folder / name)

            def run() -> subprocess.CompletedProcess[bytes]:
                return subprocess.run([sys.executable, "-IBO", str(folder / "check.py")],
                                      cwd=HERE, capture_output=True, timeout=20)

            self.assertEqual(run().returncode, 0)
            for name, old, new in (
                ("exact.py", b"f2 = ref if copy2", b"f2 = source if copy2"),
                ("exact.py", b"if early3 else f3", b"if early3 else pre3"),
                ("Counts.lean", b"35153730835199424", b"0"),
                ("Counts.lean", b"true false false false false", b"false false false false false"),
                ("Audit.lean", b"#print axioms Joint.regular", b""),
                ("Collision.lean", b"decide +kernel", b"exact True.intro"),
                ("lean-toolchain", b"4.28.0", b"4.29.0"),
            ):
                with self.subTest(file=name, change=new):
                    path = folder / name
                    source = path.read_bytes()
                    self.assertIn(old, source)
                    try:
                        path.write_bytes(source.replace(old, new, 1))
                        result = run()
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(b"Check failed", result.stderr)
                    finally:
                        path.write_bytes(source)


if __name__ == "__main__":
    unittest.main()
