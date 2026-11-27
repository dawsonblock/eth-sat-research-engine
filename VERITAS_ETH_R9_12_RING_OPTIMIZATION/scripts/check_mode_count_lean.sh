#!/usr/bin/env bash
set -euo pipefail
# Builds the Mathlib mode-count proofs and fails on sorry or any nonstandard axiom.
cd "$(dirname "$0")/../proofs_mathlib"
command -v lake >/dev/null || { echo 'Install elan with leanprover/lean4:v4.35.0 first' >&2; exit 2; }
if grep -nE '\b(sorry|admit)\b|^axiom ' ModeCount/*.lean; then
  echo 'sorry, admit or axiom present' >&2; exit 1
fi
python3 ../scripts/extract_schedule_kernels.py
python3 ../scripts/extract_native_product.py
python3 ../scripts/extract_recovery_word.py
python3 ../scripts/extract_mode_iterator.py
python3 ../scripts/extract_word_packing.py
python3 ../scripts/extract_preflight.py
python3 ../scripts/extract_root_entry.py
python3 ../scripts/extract_child_layout.py
python3 ../scripts/extract_entry.py
python3 ../scripts/extract_histogram_step.py
python3 ../scripts/extract_entry_kernel.py
python3 ../scripts/extract_packet_preparation.py
python3 ../scripts/extract_cnf_chain.py
python3 ../scripts/extract_cnf_recovery.py
python3 ../scripts/extract_sparse_dispatch.py
python3 ../scripts/extract_sparse_split.py
python3 ../scripts/extract_tanner_checks.py
python3 ../scripts/extract_cost_traversal.py
python3 ../scripts/extract_field_search.py
python3 ../scripts/extract_result_loops.py
python3 ../scripts/extract_grouped_formulas.py
lake exe cache get >/dev/null
lake build
out=$(lake env lean Axioms.lean 2>&1)
# Lean may wrap long declaration names and axiom lists across several lines.
# Match the complete inventory against the requested names and inspect each axiom.
printf '%s\n' "$out" | python3 -c '
import re, sys
from pathlib import Path

raw = sys.stdin.read()
expected = re.findall(r"^#print axioms (\S+)$", Path("Axioms.lean").read_text(), re.M)
if len(expected) != 604 or len(set(expected)) != len(expected):
    sys.exit("unexpected Axioms.lean inventory")
pattern = r"^\x27([^\x27\n]+)\x27 (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)$"
found = re.findall(pattern, raw, re.M)
if [name for name, _ in found] != expected or "sorryAx" in raw:
    sys.exit("Lean axiom report differs from the requested inventory:\n" + raw)
standard = {"propext", "Classical.choice", "Quot.sound"}
for name, report in found:
    axioms = [item.strip() for item in report.split(",")] if report else []
    if set(axioms) - standard:
        sys.exit(f"unexpected axiom in {name}: {axioms}")
    detail = "depends on axioms: [" + ", ".join(axioms) + "]" if axioms else "does not depend on any axioms"
    print(f"{name!r} {detail}")
'
echo 'PASS_MODE_COUNT_LEAN'
