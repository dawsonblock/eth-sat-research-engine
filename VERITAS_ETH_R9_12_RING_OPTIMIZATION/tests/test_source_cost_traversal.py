"""Child request traversal accounting must change when the executor changes."""
import runpy
from pathlib import Path

import pytest


def test_source_request_extent_and_control(monkeypatch):
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    monkeypatch.syspath_prepend(str(scripts))
    extractor = runpy.run_path(str(scripts / "extract_cost_traversal.py"))
    sources = extractor["sources"]()
    assert extractor["translate"](sources) == extractor["OUTPUT"].read_text()
    for module, before, after in (
        ("recovery", "range(degree+1)", "range(degree)"),
        ("parameters", "range(-L, L)", "range(-L+1, L)"),
        ("children", "range(layout.r)", "range(layout.r-1)"),
        ("executor", "if split_policy is not None and experiment is None:",
                     "if split_policy is not None and experiment is not None:"),
        ("executor", "budget=budget,strong_weights=strong_weights)",
                     "budget=budget,strong_weights=strong_weights,split_policy=True)"),
        ("packing", "*,r=64,", "*,r=32,"),
    ):
        assert before in sources[module]
        changed = dict(sources, **{module: sources[module].replace(before, after)})
        with pytest.raises(ValueError, match="unreviewed child request traversal"):
            extractor["translate"](changed)
