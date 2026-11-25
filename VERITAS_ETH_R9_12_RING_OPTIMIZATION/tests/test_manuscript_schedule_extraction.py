"""Regression checks for the Python-to-Lean arithmetic translation gate."""
from pathlib import Path
from runpy import run_path

import pytest

from veritas.research.manuscript.parameters import Schedule, hermite_nodes


ROOT = Path(__file__).resolve().parents[1]
EXTRACT = run_path(str(ROOT / "scripts/extract_schedule_kernels.py"))


def test_checked_expressions_match_the_imported_module():
    import veritas.research.manuscript.schedule_arithmetic as arithmetic

    assert Path(arithmetic.__file__).resolve() == EXTRACT["SOURCE"]
    source = EXTRACT["SOURCE"].read_text()
    translate = EXTRACT["translate"]
    assert translate(source) == EXTRACT["OUTPUT"].read_text()
    assert translate(source.replace(" >> 17", " >> 16")) != EXTRACT["OUTPUT"].read_text()
    for changed in (source.replace("max(0, width - valuation)", "width - valuation"),
                    source.replace("return height *", "print(height)\n    return height *"),
                    source + "\njet_precision = lambda *args: 1\n"):
        with pytest.raises(ValueError):
            translate(changed)


def test_level_at_and_beyond_vanishing_width():
    lam = 131072 * 7 + 1
    sched = Schedule(1 << lam)
    assert [sched.at(d) for d in (0, 1, 2, 3, 10**40)] == [
        (14, 7), (20, 3), (22, 1), (22, 0), (22, 0)]


def test_scaled_jet_metadata_across_valuation_shells():
    actual = {n.t: (n.multiplicity, n.precision) for n in hermite_nodes(5, 3, 2, 7)}
    assert actual.keys() == {-7, -6, -5, -3, -2, -1, 1, 2, 3, 5, 6, 7}
    assert actual[-3] == (16, 7 + 8*8*8 + 8*5*4)
    assert actual[6] == (8, 7 + 8*8*4 + 8*5*4)
