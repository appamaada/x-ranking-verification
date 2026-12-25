import json
import unittest
from fractions import Fraction
from itertools import product

from synthesize import certificate
from verify import check_certificate, check_policy


def thread_choice(p):
    # On a complete 2 by 2 graph every tweet extends to a perfect matching.
    return "D" if p.index(max(p)) in (0, 3) else "O"


def prefer_pair(p):
    m = max(p)
    if p[0] == p[3] == m:
        return "D"
    if p[1] == p[2] == m:
        return "O"
    return thread_choice(p)


class Tests(unittest.TestCase):
    def test_exact_grid_bounds(self):
        for cap in range(1, 9):
            with self.subTest(cap=cap):
                expected = Fraction(cap, 2*cap - 1)
                for sorted_order in (False, True):
                    cert = certificate(cap, sorted_order)
                    self.assertEqual(check_certificate(json.loads(json.dumps(cert))), expected)
                for rule, bound in [(thread_choice, Fraction(1, 2)), (prefer_pair, expected)]:
                    choices = "".join(rule(p) for p in product(range(cap + 1), repeat=4))
                    self.assertEqual(check_policy(cap, "sorted", choices), bound)

    def test_reject_broken_path(self):
        data = certificate(4, False)
        data["path"] = [data["path"][0], data["path"][-1]]
        with self.assertRaises(ValueError):
            check_certificate(data)

    def test_reject_suboptimal_policy(self):
        data = certificate(4, True)
        data["choices"] = "D" * len(data["choices"])
        with self.assertRaises(ValueError):
            check_certificate(data)


if __name__ == "__main__":
    unittest.main()
