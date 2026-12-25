"""Offline regression tests, no account, downloads or archive required."""
import csv
import json
import subprocess
import sys
from itertools import permutations
from pathlib import Path
import tempfile
import unittest

import study


def rows(k, total=105):
    return [[f"session{k}", f"2026-12-26T{k//60:02}:{k%60:02}:00Z",
             "for_you", str(i), f"code{i}"] for i in range(1, total+1)]


def write(path, records):
    with path.open("w", newline="") as out:
        w = csv.writer(out)
        w.writerow(study.HEADER)
        w.writerows(records)


class Collection(unittest.TestCase):
    def test_batch(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            all_rows = sum((rows(k) for k in range(1,101)), [])
            last = rows(101)
            last[5][-1] = "code1"
            write(src/"first.csv", reversed(all_rows + last))
            write(src/"again.csv", rows(0,104) + rows(1))
            batch, status = study.collect(src)
            self.assertEqual(len(batch), 100)
            self.assertEqual(status["incomplete"], 1)
            self.assertEqual(status["duplicate_rows"], 105)
            self.assertEqual(status["complete"], 101)
            self.assertEqual(batch, [list(range(1,106))]*100)
            reverse, _ = study.collect(src, retrospective=True)
            self.assertEqual(reverse[-1][5], 1)
            self.assertFalse(any("code" in str(a) for a in reverse))

    def test_watch_completes_and_stops(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            write(src/"ready.csv", (row for i in range(100) for row in rows(i)))
            result = subprocess.run([sys.executable, "-B", str(study.HERE / "study.py"),
                                     "--watch", str(src)], timeout=25, text=True,
                                    check=True, capture_output=True)
            data = json.loads(result.stdout)
            self.assertEqual((data["selected"], data["all_unique"], data["remaining"]), (100, 100, 0))
            self.assertTrue(all(c["spacing"]["no_gain"] == 100 for c in data["caps"]))
            self.assertNotIn("code1", result.stdout + result.stderr)
            self.assertNotIn("session0", result.stdout + result.stderr)
            self.assertEqual(list(src.iterdir()), [src/"ready.csv"])

    def test_missing_rank(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/"source.csv"
            write(f, rows(1,106)[1:])
            batch, status = study.collect(f)
            self.assertEqual((batch, status["incomplete"], status["remaining"]), ([], 1, 100))

    def test_reject_ambiguous_or_wrong_sources(self):
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp)/"input.csv"
            for ix, replacement in enumerate(["new", "2026-12-27T00:00:00Z",
                                               "following", "0", "different"]):
                one = rows(1,1)[0]
                other = one.copy()
                other[ix] = replacement
                write(f, [one, other])
                with self.assertRaises(ValueError):
                    study.collect(f)
            old = rows(1,1)[0]
            old[1] = "2026-12-24T00:00:00Z"
            write(f, [old])
            with self.assertRaises(ValueError):
                study.collect(f)


def brute(a):
    """Independently enumerate every tweet permutation for a small input."""
    n = len(a)
    out = {c: [(0,study.minimum_gap(a),0), (study.minimum_gap(a),0,0)] for c in study.CAPS}
    base = list(study.profiles(a))
    for ids in permutations(range(1,n+1)):
        try:
            gain, gap, moved, cap = study.check_order(a, ids, base)
        except ValueError:
            continue
        for c, best in out.items():
            if cap <= c:
                best[0] = max(best[0], (gain,gap,-moved))
                best[1] = max(best[1], (gap,gain,-moved))
    return out


def patterns(prefix, size):
    if len(prefix) == size:
        yield prefix
        return
    for new in sorted(set(prefix) | {len(prefix)+1}):
        yield from patterns(prefix+[new], size)


class Search(unittest.TestCase):
    def test_pilot_and_brute_force(self):
        pilot = list(range(1,106))
        for pos, who in {36:34,46:1,79:35,83:1,89:26}.items():
            pilot[pos-1] = who
        small = [a for n in range(1,7) for a in patterns([], n)]
        small.append([1,2,3,4,3,2,7])
        inputs = [pilot] + small
        results = study.solve(inputs)
        replay = list(study.audit(pilot, results[0]))
        self.assertEqual([x["gain"] for x in replay], [0,0,0,656,656])
        self.assertEqual([x["gap_gain"] for x in replay], [0,0,0,10,10])
        self.assertEqual([x["moved"] for x in replay], [0,0,0,5,5])
        partial = study.solve(small, 10)
        for a, replies, limited in zip(small, results[1:], partial):
            list(study.audit(a,replies))
            expected = brute(a)
            for r, observation in zip(limited, study.audit(a,limited)):
                known = expected[r["cap"]]
                if r["spacing_decided"]:
                    self.assertEqual(observation["gap_gain"] > 0,
                                     known[1][0] > study.minimum_gap(a))
                if r["exhaustive"]:
                    self.assertEqual(observation["gain"], known[0][0])
            for r in replies:
                self.assertTrue(r["exhaustive"])
                base = list(study.profiles(a))
                w, g, m, _ = study.check_order(a, r["order"], base)
                u, h, k, _ = study.check_order(a, r["spacing_order"], base)
                self.assertEqual([(w,g,-m), (h,u,-k)], expected[r["cap"]])

    def test_truncation(self):
        feeds = [[1,2,3,3,2,1]]
        result = study.solve(feeds, 1)
        for row in study.summarize(feeds,result)["caps"]:
            self.assertEqual(row["exhaustive"], 0)
            for kind in ("spacing", "windows"):
                self.assertEqual(row[kind]["unresolved"], 1)
                self.assertEqual(row[kind]["no_gain"], 0)

    def test_reject_bad_orders(self):
        a = [1,2,3,1,2]
        for order in [[1,2,2,4,5], [2,1,3,4,5], [4,2,3,1,5], [1,2,3,5,4]]:
            with self.assertRaises(ValueError):
                study.check_order(a,order,list(study.profiles(a)))


if __name__ == "__main__":
    unittest.main()
