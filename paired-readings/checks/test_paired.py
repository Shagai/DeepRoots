"""Exact controls on the scope of the paired experiment, using rational abstract sign laws only."""
from __future__ import annotations

from fractions import Fraction as Q
from itertools import product
import unittest

from .calculate import (
    HALF, ONE, ORIGIN, PLAIN, QTR, TARGETS, boundary, cross, direct, four,
    moments, physical, table, twins, worst_case,
)
from .inverse import (
    calibrated, candidates, physical_test, read_panels,
)
from .projection import attainable, bracket
from .quad import root


class ExactEvidence(unittest.TestCase):
    def test_one_report_deletion_is_observationally_real(self) -> None:
        rival = physical(Q(1, 3), QTR)
        right = (Q(3, 7), HALF, Q(3, 14), Q(7, 32), QTR, Q(7, 128))
        a = direct.panels(ORIGIN, PLAIN, PLAIN)
        b = direct.panels(rival, right, PLAIN)
        self.assertEqual(a["final"], b["final"])
        self.assertEqual(a["site3"], b["site3"])
        self.assertNotEqual(a["site2"], b["site2"])
        for z in product((-1, 1), repeat=3):
            self.assertEqual(sum(a["site2"][(*z, y)] for y in (-1, 1)),
                             sum(b["site2"][(*z, y)] for y in (-1, 1)))

    def test_zero_product_and_fixed_stage_are_distinct(self) -> None:
        origin = cross(ORIGIN, PLAIN, PLAIN)
        none = cross(ORIGIN, (*PLAIN[:5], Q()), PLAIN)
        self.assertFalse(candidates(none, "either", "either"))
        self.assertTrue(attainable(none, HALF))
        with self.assertRaises(ValueError):
            calibrated(none.left, Q())
        same = cross(ORIGIN, (HALF, HALF, HALF, *PLAIN[3:]), PLAIN)
        self.assertNotEqual(none, same)
        self.assertEqual(same.left.psi, 0)
        self.assertEqual(origin.left.psi, 1)
        self.assertEqual(len(candidates(same, "either", "either")), 1)
        self.assertTrue(attainable(same, HALF))

    def test_perfect_disagreement_keeps_a_singleton(self) -> None:
        inverse_times = (HALF, HALF, Q(), *PLAIN[3:])
        obs = cross(ORIGIN, inverse_times, inverse_times)
        self.assertEqual(obs.left.T, 0)
        self.assertGreater(obs.left.V, 0)
        self.assertEqual(obs.left.psi, 2)
        self.assertEqual(candidates(obs, "errors", "errors")[0].physical(obs), ORIGIN)
        self.assertFalse(candidates(obs, "timing", "either"))
        x = Q(1, 3)
        for z in [x - Q(1, 10**30), x, x + Q(1, 10**30)]:
            self.assertEqual(attainable(obs, z), x == z)
        lo, a, b, hi = bracket(obs, x, 16)
        self.assertEqual(a, b)
        self.assertTrue(lo < x < hi)
        with self.assertRaises(ValueError):
            bracket(obs, HALF)

    def test_known_negative_multiplier_and_unequal_gains(self) -> None:
        p = (Q(2, 5), Q(1, 5), Q(2, 25), Q(1, 10), Q(3, 10), Q(-3, 50))
        q = (Q(1, 4), Q(1, 7), Q(1, 14), Q(1, 5), Q(1, 4), Q(1, 20))
        obs = cross(ORIGIN, p, q)
        self.assertEqual(obs.left.psi, -2)
        self.assertIsNone(calibrated(obs.left, ONE))
        answer, = candidates(obs, "timing", "errors")
        self.assertEqual(answer.physical(obs), ORIGIN)
        self.assertEqual(answer.left.channel(), p)
        self.assertEqual(answer.right.channel(), q)
        self.assertEqual(calibrated(obs.left, Q(-2)), answer.left)

    def test_known_timing_multiplier_from_distinct_indices(self) -> None:
        # Three early items among six, two ordered draws without replacement.
        u = HALF
        h = Q(3 * 2, 6 * 5)
        g = (u, u, h, QTR, QTR, Q(1, 32))
        obs = cross(ORIGIN, g, g)
        self.assertEqual(obs.left.psi, Q(3, 5))
        sol = calibrated(obs.left, obs.left.psi / Q(6, 5))
        self.assertIsNotNone(sol)
        if sol is not None:
            self.assertEqual(sol.channel(), g)

    def test_four_disjunctive_answers_and_compatibility_trap(self) -> None:
        self.assertEqual(four(Q(1, 10**20))["rates"], TARGETS)
        a, b = twins(Q(3, 4), Q(1, 10), both=True)
        obs = cross(ORIGIN, a, a)
        self.assertEqual(obs, cross(physical(Q(1, 3), Q(1, 3)), b, b))
        self.assertEqual(obs.left.psi, 1)
        answer, = candidates(obs, "either", "either")
        self.assertEqual(answer.physical(obs), ORIGIN)

    def test_generalization_and_sensitivity(self) -> None:
        self.assertLess(worst_case(Q(6, 5), Q(3, 4), Q(1, 1000))["max_relative_deviation"], 1)
        b = Q(1, 4)
        self.assertEqual(boundary(b, Q())["relative_gap"], Q(1, 289))
        self.assertEqual(boundary(b, b**2 / 32)["relative_gap"], Q(5, 1156))

    def test_double_root_and_two_positive_quadratic_roots(self) -> None:
        for p in (Q(), Q(1, 64)):
            chan = (QTR, QTR, p, *PLAIN[3:])
            obs = cross(ORIGIN, chan, chan)
            sol, = candidates(obs, "errors", "errors")
            self.assertEqual(sol.physical(obs), ORIGIN)
            y = obs.left
            D = y.T - y.c1 * y.c2
            self.assertLess(D, 0)
            other = -y.a1 * y.a2 / (D * QTR)
            self.assertGreater(other, 0)
            self.assertEqual(other == QTR, p == 0)
            self.assertEqual(D * other**2 + (y.V - y.H) * other - y.a1 * y.a2, 0)
            if p:
                self.assertLess(2 * D * other + y.V - y.H, 0)

    def test_nonrational_retentions_across_distinct_fields(self) -> None:
        obs = moments(ORIGIN, PLAIN, PLAIN)
        left = obs.left._replace(T=obs.left.T + Q(1, 1024))
        right = obs.right._replace(T=obs.right.T + Q(1, 2048))
        obs = read_panels(table(obs._replace(left=left, right=right)))
        sol, = candidates(obs, "either", "either")
        self.assertEqual(sol.left.s * sol.left.s, Q(1, 17))
        self.assertEqual(sol.right.s * sol.right.s, Q(2, 33))
        self.assertEqual(sol.compare_reference(obs, Q(1, 3)), -1)
        self.assertEqual(sol.compare_reference(obs, QTR), 1)
        with self.assertRaises(ValueError):
            sol.physical(obs)

    def test_copy_and_reference_boundaries_remain_strict(self) -> None:
        obs = moments(ORIGIN, PLAIN, PLAIN)
        # w2=w3=1/4 yields product 1/16. Choose C on each strict cut.
        s = root(QTR)
        self.assertTrue(physical_test(obs, s, s))
        self.assertFalse(physical_test(obs._replace(C=Q(1, 16)), s, s))
        self.assertFalse(physical_test(obs._replace(C=Q(5, 16)), s, s))

    def test_projected_interval_vs_unrestricted_final_law(self) -> None:
        obs = cross(ORIGIN, twins(Q(3, 4), HALF)[0], twins(Q(4, 5), HALF)[0])
        for j in range(129):
            x = Q(j, 128)
            self.assertEqual(attainable(obs, x), bool(x and 3 * x**2 < 2))
        self.assertTrue(attainable(obs, Q(1, 10**35)))
        with self.assertRaises(TypeError):
            attainable(obs, 0.25)  # type: ignore[arg-type]

    def test_corruptions_are_not_normalized_silently(self) -> None:
        result = table(moments(ORIGIN, PLAIN, PLAIN))
        k = (1, 1, 1)
        with self.assertRaises(ValueError):
            read_panels({**result, "other": {}})
        x = result["final"][k]
        result["final"][k] = float(x)  # type: ignore[assignment]
        with self.assertRaises(TypeError):
            read_panels(result)
        result["final"][k] = x + Q(1, 512)
        result["final"][(-1, -1, -1)] -= Q(1, 512)
        with self.assertRaisesRegex(ValueError, "sign reversal"):
            read_panels(result)
        del result["final"][k]
        with self.assertRaisesRegex(ValueError, "labels"):
            read_panels(result)


if __name__ == "__main__":
    unittest.main()
