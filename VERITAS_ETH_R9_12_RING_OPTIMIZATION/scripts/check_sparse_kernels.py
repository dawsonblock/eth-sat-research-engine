"""Compare the checked sparse-query kernels with the Python implementation."""
import json
from itertools import combinations
from math import comb
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from veritas.research.manuscript.sparse import (
    _divmod_h, idempotent_coefficients, subset_unrank,
)

PROOFS = Path(__file__).resolve().parents[1] / "proofs_mathlib"


def indicator_polynomial(length):
    result = [0] * (2 * length)
    for i in range(length + 1):
        for j in range(length):
            result[i + j] += (-1)**i * comb(length, i) * comb(length + j - 1, j)
    return result


def main():
    random = Random(12859)
    inputs = [[], [0], [1], [0, 0, 0], [-1, 0, 7, -7, 0]]
    inputs += [[random.randint(-1000, 1000) for _ in range(length)]
               for length in range(2, 49)]
    orders = range(1, 17)
    cases = [(ell, indicator_polynomial(ell)) for ell in orders]
    source = """import ModeCount.SparseDivision
import ModeCount.SparseSubsetIndex
import Lean.Data.Json
open ModeCount
def main : IO Unit := do
  let line ← (← IO.getStdin).getLine
  let json ← IO.ofExcept (Lean.Json.parse line)
  let (inputs, cases) ← IO.ofExcept (Lean.fromJson? (α := List (List ℤ) × List (ℕ × List ℤ)) json)
  for xs in inputs do
    let (q,(a,b)) := SparseDivision.divide xs
    IO.println (Lean.toJson (q,[a,b])).compress
  for (n,xs) in cases do
    IO.println (Lean.toJson (SparseDivision.expansion n xs)).compress
  for n in List.range 9 do
    for k in List.range (n+1) do
      for rank in List.range ((n.choose k)+1) do
        IO.println (Lean.toJson (SparseSubsetIndex.decode n k rank)).compress
"""
    expected = []
    for raw in inputs:
        quotient, remainder = _divmod_h(raw)
        expected.append([quotient, list(remainder)])
    for ell in orders:
        expected.append([list(pair) for pair in idempotent_coefficients(ell)])
    subset_cases = 0
    for n in range(9):
        for k in range(n + 1):
            for rank, subset in enumerate(combinations(range(n), k)):
                if subset_unrank(n, k, rank) != subset:
                    raise ValueError(f"incorrect Python subset at {(n, k, rank)}")
                expected.append([i in subset for i in range(n)])
                subset_cases += 1
            expected.append(None)
    with TemporaryDirectory() as tmp:
        driver = Path(tmp) / "SparseChecks.lean"
        driver.write_text(source)
        result = subprocess.run(["lake", "env", "lean", "--run", str(driver)], cwd=PROOFS,
                                input=json.dumps([inputs, cases]) + "\n", text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout[-4000:])
    actual = [json.loads(line) for line in result.stdout.splitlines()]
    if len(actual) != len(expected):
        raise ValueError(f"expected {len(expected)} records, received {len(actual)}")
    for index, (returned, reference) in enumerate(zip(actual, expected)):
        if returned != reference:
            raise ValueError(f"record {index} differs: {returned} versus {reference}")
    print(json.dumps(dict(divisions=len(inputs), indicator_orders=len(orders),
                          valid_subset_indices=subset_cases, records=len(actual))))


if __name__ == "__main__":
    main()
