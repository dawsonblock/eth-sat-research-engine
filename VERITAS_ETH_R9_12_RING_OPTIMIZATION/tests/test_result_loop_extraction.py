from pathlib import Path
from runpy import run_path

import pytest


def test_extracted_bounds_and_return_guard(monkeypatch):
    root = Path(__file__).resolve().parents[1]
    monkeypatch.syspath_prepend(str(root / "scripts"))
    gate = run_path(str(root / "scripts/extract_result_loops.py"))
    executor, ring, sparse = [(gate["SOURCE"] / name).read_text()
                              for name in ("executor.py", "ring.py", "sparse.py")]
    expected = gate["OUTPUT"].read_text()
    translate = gate["translate"]
    assert translate(executor, ring, sparse) == expected
    assert translate(executor.replace("any(row[1:])", "any(row[2:])"), ring, sparse) != expected
    assert translate(executor, ring.replace("min(self.ell-i, len(b))",
                                            "min(self.ell, len(b))"), sparse) != expected
    assert translate(executor, ring, sparse.replace("(count - 1).bit_length()",
                                                   "count.bit_length()")) != expected
    with pytest.raises(ValueError):
        translate(executor, ring.replace("self.scalar_mul(x,b[j])", "self.scalar_mul(x,b[i])"), sparse)
