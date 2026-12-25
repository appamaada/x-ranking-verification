"""One-account For You study. Read authorized local files only. Print aggregates only."""
import argparse
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
CAPS = (1, 2, 5, 10, 20)
SIZE, TARGET = 105, 100
BUDGET = 50_000
HEADER = ["snapshot", "started_utc", "feed", "rank", "author"]


def labels(authors):
    first = {}
    return [first.setdefault(x, i) for i, x in enumerate(authors, 1)]


def collect(source, retrospective=False):
    """Treat the input as a cumulative export. No persistent cross-session keys."""
    paths = sorted(source.glob("*.csv")) if source.is_dir() else [source]
    if HERE.parent in source.resolve().parents or source.resolve() == HERE.parent:
        raise ValueError("Keep account inputs in a dedicated directory outside the repository.")
    sessions, starts, duplicate_rows = {}, {}, 0
    for path in paths:
        if path.is_symlink() or not path.is_file():
            raise ValueError("Expected ordinary CSV files.")
        with path.open(newline="", encoding="utf-8-sig") as f:
            rows = csv.reader(f, strict=True)
            if next(rows, []) != HEADER:
                raise ValueError("Expected exactly " + ",".join(HEADER))
            for line, row in enumerate(rows, 2):
                if len(row) != 5 or any(not v or v != v.strip() for v in row):
                    raise ValueError(f"Malformed or missing field at line {line}.")
                sid, date, feed, rank, author = row
                if feed != "for_you":
                    raise ValueError(f"Wrong timeline at line {line}.")
                try:
                    ts = datetime.strptime(date, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
                    pos = int(rank)
                except ValueError:
                    raise ValueError(f"Expected UTC seconds and integer rank at line {line}.") from None
                if not retrospective and ts < datetime(2026, 12, 26, tzinfo=timezone.utc):
                    raise ValueError("Pre-study data. Use a separate retrospective run.")
                if pos < 1 or rank != str(pos):
                    raise ValueError(f"Invalid rank at line {line}.")
                if starts.setdefault(sid, ts) != ts:
                    raise ValueError("A session ID was reused with a different timestamp.")
                posts = sessions.setdefault(sid, {})
                if pos in posts:
                    if posts[pos] != author:
                        raise ValueError("Conflicting author codes for the same session and rank.")
                    duplicate_rows += 1
                else:
                    posts[pos] = author
    # Stable session identifiers are needed to distinguish reruns of one export
    # from real feeds with the same sequence of repeated authors.
    if len(set(starts.values())) != len(starts):
        raise ValueError("Ambiguous sessions with the same start time. Check export IDs.")
    full = []
    partial = 0
    for sid in sorted(sessions, key=starts.get):
        posts = sessions[sid]
        if not all(i in posts for i in range(1, SIZE + 1)):
            partial += 1
            continue
        full.append(labels(posts[i] for i in range(1, SIZE + 1)))
    # Prospective captures use first 100. A retrospective export uses latest 100.
    sample = full[-TARGET:] if retrospective else full[:TARGET]
    return sample, dict(complete=len(full), selected=len(sample), incomplete=partial,
                        duplicate_rows=duplicate_rows, remaining=TARGET-len(sample))


def minimum_gap(seq):
    previous, gap = {}, len(seq)
    for i, a in enumerate(seq):
        if a in previous:
            gap = min(gap, i - previous[a] - 1)
        previous[a] = i
    return gap


def profiles(seq):
    """Direct counts. Equal lengths let us compare numerators of shares and HHI."""
    for left in range(len(seq)):
        freq = {}
        peak = squares = 0
        for right in range(left, len(seq)):
            a = seq[right]
            freq[a] = k = freq.get(a, 0) + 1
            squares += 2*k - 1
            peak = max(peak, k)
            yield len(freq), peak, squares


def check_order(a, order, original):
    n = len(a)
    if any(type(x) is not int for x in order) or sorted(order) != list(range(1, n+1)):
        raise ValueError("Not a permutation.")
    last, after = {}, []
    for pos, tweet in enumerate(order, 1):
        author = a[tweet-1]
        if (author not in last and pos != author) or last.get(author, 0) >= tweet:
            raise ValueError("Author constraints violated.")
        last[author] = tweet
        after.append(author)
    gains = 0
    for (d, p, h), (e, q, j) in zip(original, profiles(after)):
        if e < d or q > p or j > h:
            raise ValueError("A window deteriorated.")
        gains += int(e > d)
    moves = [abs(i-t) for i, t in enumerate(order, 1)]
    return gains, minimum_gap(after), sum(bool(m) for m in moves), max(moves)


def audit(a, answers):
    if labels(a) != a or not 1 <= len(a) <= SIZE:
        raise ValueError("Invalid first-appearance codes.")
    if [r["cap"] for r in answers] != list(CAPS):
        raise ValueError("Unexpected movement limits.")
    original = list(profiles(a))
    known = {}
    before = minimum_gap(a)
    last_gain, last_gap = 0, before
    for r in answers:
        cap = r["cap"]
        if any(type(r[k]) is not bool for k in ("exhaustive", "spacing_decided")):
            raise ValueError("Missing completion flag.")
        for field in ("order", "spacing_order"):
            key = tuple(r[field])
            if key not in known:
                known[key] = check_order(a, key, original)
            if known[key][3] > cap:
                raise ValueError("Movement limit exceeded.")
        gain, g_gap, moved, _ = known[tuple(r["order"])]
        s_gain, gap, s_moved, _ = known[tuple(r["spacing_order"])]
        if (gain != r["gain"] or gain < max(last_gain, s_gain) or
                gap < max(last_gap, g_gap)):
            raise ValueError("Inconsistent witness or objective.")
        if (gap > before or r["exhaustive"]) and not r["spacing_decided"]:
            raise ValueError("Inconsistent spacing decision.")
        last_gain, last_gap = gain, gap
        yield dict(cap=cap, exhaustive=r["exhaustive"], gain=gain, moved=moved,
                   gap_gain=gap-before, spacing_moved=s_moved, spacing_decided=r["spacing_decided"])


def solve(samples, budget=BUDGET):
    """No private data in command arguments, compiler inputs, logs or files."""
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "search"
        subprocess.run(["rustc", "--edition=2021", "-O", str(HERE / "search.rs"),
                        "-o", str(exe)], check=True)
        data = "".join(" ".join(map(str, a)) + "\n" for a in samples)
        result = subprocess.run([str(exe), str(budget)], input=data, text=True,
                                capture_output=True, check=True)
        lines = result.stdout.splitlines()
        if len(lines) != len(samples):
            raise ValueError("Wrong number of results.")
        return [json.loads(line) for line in lines]


def summarize(samples, solutions):
    if not samples or len(solutions) != len(samples) or len({len(a) for a in samples}) != 1:
        raise ValueError("Expected a nonempty uniform sample and one solution per input.")
    groups = {c: [] for c in CAPS}
    for a, replies in zip(samples, solutions):
        for result in audit(a, replies):
            groups[result["cap"]].append(result)
    n = len(samples[0])
    out = dict(snapshots=len(samples), posts=n, windows=n*(n+1)//2,
               all_unique=sum(len(set(a)) == n for a in samples), caps=[])
    for cap, group in groups.items():
        row = dict(cap=cap, exhaustive=sum(r["exhaustive"] for r in group))
        for name, field, move_field in [("windows", "gain", "moved"),
                                        ("spacing", "gap_gain", "spacing_moved")]:
            wins = [r for r in group if r[field] > 0]
            decision = "spacing_decided" if name == "spacing" else "exhaustive"
            unknown = sum(not r[field] and not r[decision] for r in group)
            row[name] = dict(improved=len(wins), unresolved=unknown,
                             no_gain=len(group)-len(wins)-unknown,
                             median_gain=statistics.median(r[field] for r in group),
                             median_gain_on_wins=statistics.median(r[field] for r in wins) if wins else None,
                             median_moved_on_wins=statistics.median(r[move_field] for r in wins) if wins else None)
        out["caps"].append(row)
    return out


def historical(archive):
    sys.path.insert(0, str(HERE.parent / "Feed-Pilot"))
    from feeds import read_feeds
    feeds = read_feeds(archive)
    return [labels(r[i] for i in range(1,101)) for r in feeds.values() if len(r) == 100]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Local CSV, dedicated CSV directory or historical archive")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--historical", action="store_true", help="Run the separate 2023 benchmark")
    mode.add_argument("--retrospective", action="store_true", help="Existing sessions in a separate account export")
    parser.add_argument("--watch", action="store_true", help="Wait for 100 complete sessions in a local directory")
    args = parser.parse_args()
    if args.watch and (args.historical or not args.source.is_dir()):
        parser.error("--watch requires a local directory for one account.")
    if args.historical:
        sample = historical(args.source)
        status = {"source": "historical_2023"}
    else:
        status = None
        while True:
            sample, progress = collect(args.source, args.retrospective)
            if status != progress:
                print(json.dumps(progress), file=sys.stderr, flush=True)
                status = progress
            if len(sample) == TARGET:
                break
            if not args.watch:
                return 2
            time.sleep(60)
        status["source"] = "retrospective" if args.retrospective else "prospective"
    print(json.dumps({**status, **summarize(sample, solve(sample))}, indent=2))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, csv.Error, OSError, subprocess.CalledProcessError) as err:
        if isinstance(err, ValueError) and not isinstance(err, UnicodeError):
            print("Stopped.", err, file=sys.stderr)
        else:
            print("Stopped. Check the input format, access and Rust toolchain.", file=sys.stderr)
        sys.exit(1)
