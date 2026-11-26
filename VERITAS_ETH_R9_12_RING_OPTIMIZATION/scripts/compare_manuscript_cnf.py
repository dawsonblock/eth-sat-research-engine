"""Run the public manuscript DIMACS route, sharpSAT and Z3 under one wall limit."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import platform
import random
import re
import subprocess
import sys
import tempfile
from threading import Timer
from time import monotonic

ROOT = Path(__file__).resolve().parents[1]


def instances():
    yield "empty-clause", 4, [()]
    yield "one-clause", 3, [(1, -2, 3)]
    for n, density in ((8, 2), (24, 2), (24, 5), (64, 4)):
        rng = random.Random(1024 * n + density)
        clauses = [tuple(v if rng.getrandbits(1) else -v for v in rng.sample(range(1, n + 1), 3))
                   for _ in range(n * density)]
        yield f"random-{n}-{density}", n, clauses


def trial(command, directory, seconds, env):
    with tempfile.TemporaryFile() as output:
        start = monotonic()
        process = subprocess.Popen(command, cwd=directory, env=env, stdout=output, stderr=output)
        timer = Timer(seconds, process.kill)
        timer.start()
        try:
            _, status, usage = os.wait4(process.pid, 0)
        finally:
            timer.cancel()
            timer.join()
        elapsed = monotonic() - start
        process.returncode = os.waitstatus_to_exitcode(status)
        output.seek(0)
        log = output.read().decode(errors="replace")
    # Darwin reports bytes, Linux reports KiB.
    rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return {"elapsed_seconds": elapsed, "peak_rss_bytes": rss, "exit": process.returncode}, log


def parse(engine, log):
    if engine == "sharpSAT":
        counts = re.findall(r"^# solutions\s*\n([0-9]+)\s*\n# END", log, re.M)
        if len(counts) == 1:
            return {"status": "solved", "count": int(counts[0])}
    elif engine == "Z3":
        decisions = re.findall(r"^s (UNSATISFIABLE|SATISFIABLE)$", log, re.M)
        if len(decisions) == 1:
            return {"status": "solved", "sat": decisions[0] == "SATISFIABLE"}
    else:
        receipt = json.loads(log)
        if receipt["status"] == "INCONCLUSIVE_RESOURCE_LIMIT":
            return {"status": "resource_limit", "reason": receipt.get("reason")}
        if type(receipt.get("count")) is int and receipt["status"].startswith("PASS_"):
            return {"status": "solved", "count": receipt["count"], "route": receipt.get("route")}
    raise ValueError(f"unrecognized {engine} response: {log[-500:]}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sharp-sat", required=True, type=Path)
    parser.add_argument("--z3", required=True, type=Path)
    parser.add_argument("--seconds", type=int, default=10)
    args = parser.parse_args()
    if args.seconds < 1:
        parser.error("positive wall time required")
    bins = {"sharpSAT": args.sharp_sat.resolve(), "Z3": args.z3.resolve()}
    env = dict(os.environ, PYTHONPATH=str(ROOT / "src"), VERITAS_RING_BACKEND="cpp")
    report = {"platform": platform.platform(), "seconds_per_trial": args.seconds,
              "python": sys.version, "binary_sha256": {k: hashlib.sha256(p.read_bytes()).hexdigest()
                                                      for k, p in bins.items()}, "trials": []}
    with tempfile.TemporaryDirectory() as directory:
        cnf = Path(directory) / "instance.cnf"
        for name, n, clauses in instances():
            body = f"p cnf {n} {len(clauses)}\n" + "".join(
                " ".join(map(str, (*row, 0))) + "\n" for row in clauses)
            cnf.write_text(body)
            results = {}
            for engine, command in (
                ("VERITAS", [sys.executable, "-m", "veritas.research.manuscript.cli",
                             "count-manuscript", "--dimacs", cnf, "--max-seconds", str(args.seconds)]),
                ("sharpSAT", [bins["sharpSAT"], cnf]), ("Z3", [bins["Z3"], "-dimacs", cnf]),
            ):
                record, log = trial(command, directory, args.seconds, env)
                if record["exit"] == -9 and record["elapsed_seconds"] >= args.seconds:
                    record["status"] = "timeout"
                elif record["exit"] == 0:
                    record.update(parse(engine, log))
                else:
                    record.update(status="error", diagnostic=log[-500:])
                results[engine] = record
            counts = {x["count"] for x in results.values() if "count" in x}
            exhaustive_count = None
            if n <= 8:
                exhaustive_count = sum(
                    all(any(bits[abs(lit) - 1] == (lit > 0) for lit in row) for row in clauses)
                    for bits in itertools.product((False, True), repeat=n)
                )
                counts.add(exhaustive_count)
            decisions = {c > 0 for c in counts} | {r["sat"] for r in results.values() if "sat" in r}
            report["trials"].append({"name": name, "input_sha256": hashlib.sha256(body.encode()).hexdigest(),
                                     "dimacs": body, "exhaustive_count": exhaustive_count,
                                     "results": results, "disagreement": len(counts)>1 or len(decisions)>1})
    print(json.dumps(report, indent=2))
    return int(any(t["disagreement"] or any(r["status"] == "error" for r in t["results"].values())
                   for t in report["trials"]))


if __name__ == "__main__":
    raise SystemExit(main())
