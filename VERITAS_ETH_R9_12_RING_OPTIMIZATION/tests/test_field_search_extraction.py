from pathlib import Path
from runpy import run_path

import pytest


ROOT = Path(__file__).resolve().parents[1]
GATE = run_path(str(ROOT / "scripts/extract_field_search.py"))
GF = (ROOT / "src/veritas/research/eth_arithmetic/gf2.py").read_text()
RING = (ROOT / "src/veritas/research/manuscript/ring.py").read_text()


def test_selector_extraction_and_predicate_changes():
    reference = GATE["OUTPUT"].read_text()
    assert GATE["extract"](GF, RING) == reference
    assert GATE["extract"](GF.replace("(d//k)>1", "(d//k)>2"), RING) != reference
    assert GATE["extract"](GF, RING.replace("(1 << degree)|low", "(1 << degree)^low")) != reference


@pytest.mark.parametrize("before,after", [
    ("degree(a)-d", "degree(a)-d+1"),
    ("while b:\n        a,b=b,mod(a,b)", "while b:\n        a,b=b,mod(b,a)"),
    ("return y==x", "return True"),
])
def test_binary_kernel_drift_is_rejected(before, after):
    assert before in GF
    with pytest.raises(ValueError):
        GATE["extract"](GF.replace(before, after), RING)


def test_candidate_order_cannot_change():
    with pytest.raises(ValueError):
        GATE["extract"](GF, RING.replace("range(1, 1 << degree, 2)", "range(3, 1 << degree, 2)"))
