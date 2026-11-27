from pathlib import Path
from runpy import run_path

import pytest


def test_grouped_source_contract(monkeypatch):
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    monkeypatch.syspath_prepend(str(scripts))
    gate = run_path(str(scripts / "extract_grouped_formulas.py"))
    source = gate["SOURCE"].read_text()
    expected = gate["OUTPUT"].read_text()
    translate = gate["translate"]
    assert translate(source) == expected
    for old, new in (("2 * (ell - 1)", "3 * (ell - 1)"),
                     ("total <= K", "total < K"),
                     ("p = ell = n + 1", "p = ell = n")):
        assert translate(source.replace(old, new)) != expected
    for old, new in (("counters[pos] += 1", "counters[pos] += 2"),
                     ("-(-max(network.wires, p_from(modulus), ell) // s)", "network.wires // s"),
                     ("size_constant=size_constant, budget=budget", "size_constant=s, budget=budget"),
                     ("total += row[-1]", "total += row[0]"),
                     ("tuple(row[0] for row", "tuple(row[-1] for row"),
                     ("index |= bit << j", "index |= bit << (j+1)"),
                     ("widths[gg][h] for gg in range(g)", "widths[g][gg] for gg in range(g)"),
                     ("if checked > limit:", "if checked >= limit:"),
                     ("tuple(zip(*sizes))", "tuple(sizes)"),
                     ("dp[available - d]", "dp[available]"),
                     ("(coefficient - 1).bit_length()", "coefficient.bit_length()"),
                     ("root * root == lam", "root * root <= lam"),
                     ("> D_star)", ">= D_star)"),
                     ("if counts[v] == 0", "if counts[v] > 0")):
        with pytest.raises(ValueError):
            translate(source.replace(old, new))
