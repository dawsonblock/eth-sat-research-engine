"""Export the contraction theorem inventory and verify it with lean4lean."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

PROJECT = Path(__file__).resolve().parents[1] / "proofs_mathlib"


def digest(path):
    with path.open("rb") as stream:
        h = hashlib.sha256()
        while block := stream.read(1 << 20):
            h.update(block)
        return h.hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", required=True, type=Path)
    args = parser.parse_args()
    out = args.output_dir.resolve()
    out.mkdir(parents=True, exist_ok=True)
    declarations = out / "declarations.jsonl"
    receipt = out / "kernel.json"
    if declarations.exists() or receipt.exists():
        parser.error("choose an output directory without a prior proof export")
    roots = re.findall(r"^#print axioms (\S+)$", (PROJECT / "Axioms.lean").read_text(), re.M)
    if not roots or len(roots) != len(set(roots)):
        raise ValueError("empty or repeated theorem roots")
    lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=PROJECT, text=True).strip())
    binaries = {name: lean.with_name(name) for name in ("lake", "leanexport", "lean4lean")}
    for name, path in binaries.items():
        if not path.is_file():
            raise FileNotFoundError(f"Missing {name} for {lean.parent}: {path}")
    with declarations.open("xb") as corpus:
        subprocess.run([binaries["lake"], "env", binaries["leanexport"], "ModeCount", "--", *roots],
                       cwd=PROJECT, stdout=corpus, check=True)
    check = subprocess.run([binaries["lean4lean"], "--import", declarations], cwd=PROJECT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=True, text=True)
    result = re.search(r"checked (\d+) declarations", check.stdout)
    if not result:
        raise RuntimeError(f"unrecognized kernel response: {check.stdout[-300:]}")
    evidence = dict(roots=roots, checked_declarations=int(result[1]),
                    toolchain=(PROJECT / "lean-toolchain").read_text().strip(),
                    binaries={k: digest(v) for k,v in binaries.items()},
                    export_sha256=digest(declarations), export_bytes=declarations.stat().st_size)
    receipt.write_text(json.dumps(evidence, indent=2) + "\n")
    print(f"Exported {len(roots)} roots; {check.stdout.strip()}")


if __name__ == "__main__":
    main()
