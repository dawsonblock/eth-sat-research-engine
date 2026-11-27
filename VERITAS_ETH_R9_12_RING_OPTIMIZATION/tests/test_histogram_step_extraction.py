from pathlib import Path
from runpy import run_path

import pytest


def test_indexed_step_matches_source_and_rejects_loop_mutations(monkeypatch):
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    monkeypatch.syspath_prepend(str(scripts))
    gate = run_path(str(scripts / "extract_histogram_step.py"))
    source = gate["SOURCE"].read_text()
    assert gate["translate"](source) == gate["OUTPUT"].read_text()

    for original, mutation in (
        ("constants < 0", "constants <= 0"),
        ("yield tuple(word)", "yield word"),
        ("pivot = rows - 2", "pivot = rows - 1"),
        ("word[pivot] >= word[pivot + 1]", "word[pivot] > word[pivot + 1]"),
        ("word[successor] <= word[pivot]", "word[successor] < word[pivot]"),
        ("= word[successor], word[pivot]", "= word[pivot], word[successor]"),
        ("left += 1", "left += 2"),
    ):
        assert original in source
        with pytest.raises(ValueError):
            gate["translate"](source.replace(original, mutation, 1))
