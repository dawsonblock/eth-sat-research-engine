import runpy
from pathlib import Path

import pytest

from veritas.research.manuscript import hashes


def test_shortened_columns_from_left_and_right_ports(monkeypatch):
    shifts = (3, 0, 1, 2, 2, 1, 0, 3)
    local_row = 0b10111101
    monkeypatch.setattr(hashes, "sparse_check_parameters", lambda m, B, n: (1, 20000, 8))
    monkeypatch.setattr(hashes, "_local_code", lambda *args: (local_row,))
    monkeypatch.setattr(hashes, "_biased_shifts", lambda *args: shifts)
    # Construct the reference column by column, including the final partial vertex.
    for m in (17, 29, 32):
        found = hashes.sparse_checks(m, [()] * m, 1)
        expected = [0] * 8
        for index in range(m):
            left, port = divmod(index, 8)
            if (local_row >> port) & 1:
                expected[left] |= 1 << index
                expected[4 + (left ^ shifts[port])] |= 1 << index
        assert tuple(expected) == found
        assert all(row.bit_length() <= m for row in found)


@pytest.mark.parametrize("before, after", [
    ("v ^ shifts[j]", "v | shifts[j]"),
    ("e < m and", "e <= m and"),
    ("not any((row & word)", "not all((row & word)"),
    ("abs(_walsh_sum", "int(_walsh_sum"),
    ("mu = m.bit_length()", "mu = n.bit_length()"),
])
def test_search_source_mutations(before, after):
    check = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_tanner_checks.py"))
    source = check["SOURCE"].read_text()
    check["verify"](source)
    assert before in source
    with pytest.raises(ValueError):
        check["verify"](source.replace(before, after))
