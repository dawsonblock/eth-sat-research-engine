"""Measure the Python and C++ ring kernels inside two complete finite workloads."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import runpy
from statistics import median
import subprocess
import sys
from time import perf_counter

ROOT = Path(__file__).resolve().parents[1]


def worker():
    from veritas.research.manuscript.cnf import Formula, count_fixed_density
    from veritas.research.manuscript.ring import _native_mul

    formula = Formula(3, ((1, 2), (-1, 3)))
    fixture = runpy.run_path(str(ROOT / "scripts/validate_manuscript_certified_two_level.py"))
    # Exclude imports and replay from producer timings.
    start = perf_counter()
    result = count_fixed_density(formula)
    direct = perf_counter() - start
    if result["count"] != 4:
        raise ValueError(result)

    start = perf_counter()
    cert = fixture["produce"]()
    recursive = perf_counter() - start
    fixture["replay"](cert)
    events = json.dumps(cert["events"], separators=(",", ":"), sort_keys=True)
    return {
        "backend": "cpp" if _native_mul else "python",
        "seconds": {"fixed_density_count": direct, "two_level_producer": recursive},
        "evidence": {"count": result["count"], "count_work": result["ledger"]["work_units"],
                     "recursive_result": cert["report"]["result"],
                     "recursive_work": cert["report"]["ledger"]["work_units"],
                     "event_count": len(cert["events"]),
                     "events_sha256": hashlib.sha256(events.encode()).hexdigest()}
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worker", action="store_true")
    parser.add_argument("--rounds", type=int, default=7)
    args = parser.parse_args()
    if args.worker:
        print(json.dumps(worker()))
        return
    if args.rounds < 1:
        parser.error("positive rounds required")
    samples = {"python": [], "cpp": []}
    evidence = None
    for i in range(args.rounds):
        for backend in (("python", "cpp") if i % 2 == 0 else ("cpp", "python")):
            env = dict(os.environ, VERITAS_RING_BACKEND=backend)
            run = subprocess.check_output([sys.executable, __file__, "--worker"], env=env)
            record = json.loads(run)
            if record["backend"] != backend or (evidence and record["evidence"] != evidence):
                raise RuntimeError("backend, numerical result, work, or recursive transcript differed")
            evidence = record["evidence"]
            samples[backend].append(record["seconds"])
    timings = {}
    for case in samples["python"][0]:
        times = {key: median(row[case] for row in runs) for key, runs in samples.items()}
        timings[case] = dict(times, speedup=times["python"]/times["cpp"])
    print(json.dumps(dict(host=platform.platform(), python=sys.version, samples=samples,
                          median_seconds=timings, evidence=evidence), indent=2))


if __name__ == "__main__":
    main()
