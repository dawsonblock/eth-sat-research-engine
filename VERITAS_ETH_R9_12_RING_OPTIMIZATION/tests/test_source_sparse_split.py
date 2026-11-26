from itertools import product
from pathlib import Path
import runpy

import pytest

from veritas.research.manuscript.resources import Budget
from veritas.research.manuscript.sparsify import _children, normalize_antichain


def test_sparse_child_equations_partition_declared_assignments():
    clauses = ((1, 2), (1, -2), (2, -3), (1, -3, 4), (4, -4), (1, 2, 4))
    source = normalize_antichain(clauses)
    for core in ((1,), (-2,), (1, -3), (2, -2), ()):
        a, b = _children(source, 2, frozenset(core), Budget())
        for bits in product((False, True), repeat=5):
            def satisfies(rows):
                return all(any(bits[abs(lit)-1] == (lit > 0) for lit in row) for row in rows)
            assert int(satisfies(a)) + int(satisfies(b)) == int(satisfies(clauses))


def test_sparse_source_correspondence_rejects_omissions():
    tool = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_sparse_split.py"))
    source, proof = tool["SOURCE"].read_text(), tool["PROOF"].read_text()
    tool["verify"](source, proof)
    with pytest.raises(ValueError):
        tool["verify"](source.replace("set(G) | petals | units", "set(G) | petals"), proof)
    with pytest.raises(ValueError):
        tool["verify"](source, proof.replace("c.card = k ∧ H ⊆ c", "H ⊆ c"))
