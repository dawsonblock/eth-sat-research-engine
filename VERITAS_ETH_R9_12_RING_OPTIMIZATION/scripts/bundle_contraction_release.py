"""Bundle a clean source revision, checked kernel export, wheels and validation evidence."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import tempfile
from zipfile import ZIP_DEFLATED, ZipFile

SOURCE = Path(__file__).resolve().parents[1]


def digest(stream):
    h = sha256()
    while block := stream.read(1 << 20):
        h.update(block)
    return h.hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=SOURCE.parent)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("evidence", "proof", "output"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--wheel", required=True, action="append", type=Path)
    args = parser.parse_args()
    revision = git("rev-parse", "HEAD").decode().strip()
    if git("status", "--porcelain", "--", SOURCE.name):
        parser.error("source differs from HEAD")
    receipt = json.loads((args.proof / "kernel.json").read_text())
    with (args.proof / "declarations.jsonl").open("rb") as stream:
        if digest(stream) != receipt["export_sha256"] or receipt["checked_declarations"] < 1:
            parser.error("kernel export differs from independent checker receipt")
    if args.output.exists():
        parser.error("choose an unused ZIP path")
    release = json.loads((args.evidence / "qualification.json").read_text())
    if release["revision"] != revision:
        parser.error("qualification evidence differs from HEAD")
    tree = revision + ":" + SOURCE.name
    with tempfile.TemporaryDirectory(dir=args.output.parent) as directory:
        temp = Path(directory) / "bundle.zip"
        subprocess.run(["git", "archive", "--format=zip", "--prefix=source/", "-o", str(temp), tree],
                       cwd=SOURCE.parent, check=True)
        with ZipFile(temp, "a", ZIP_DEFLATED) as archive:
            for wheel in args.wheel:
                archive.write(wheel, "wheel/" + wheel.name)
            for path in sorted(args.evidence.rglob("*")):
                if path.is_file():
                    archive.write(path, "validation/" + path.relative_to(args.evidence).as_posix())
            for name in ("declarations.jsonl", "kernel.json"):
                archive.write(args.proof / name, "proof/" + name)
            archive.writestr("REVISION.txt", revision + "\n")
            sums = []
            for name in sorted(archive.namelist()):
                if not name.endswith("/"):
                    with archive.open(name) as stream:
                        sums.append(f"{digest(stream)}  {name}\n")
            archive.writestr("SHA256SUMS", "".join(sums))
        with ZipFile(temp) as archive:
            names = archive.namelist()
            if len(set(names)) != len(names):
                raise ValueError("duplicate archive names")
            files = {name for name in names if not name.endswith("/")}
            expected = set(git("ls-tree", "-rz", "--name-only", tree).decode().split("\0")[:-1])
            if {p.removeprefix("source/") for p in files if p.startswith("source/")} != expected:
                raise ValueError("source inventory differs from Git tree")
            sums = archive.read("SHA256SUMS").decode().splitlines()
            if {s.split("  ", 1)[1] for s in sums} != files - {"SHA256SUMS"}:
                raise ValueError("incomplete archive manifest")
            for line in sums:
                expected_hash, name = line.split("  ", 1)
                with archive.open(name) as stream:
                    if digest(stream) != expected_hash:
                        raise ValueError(f"archive readback differs for {name}")
        os.replace(temp, args.output)
    with args.output.open("rb") as stream:
        print(json.dumps(dict(path=str(args.output), bytes=args.output.stat().st_size,
                              files=len(files), sha256=digest(stream), revision=revision)))


if __name__ == "__main__":
    main()
