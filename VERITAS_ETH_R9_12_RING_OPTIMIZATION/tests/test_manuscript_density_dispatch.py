import json
from pathlib import Path
import runpy

import pytest

from veritas.research.manuscript import cli, cnf
from veritas.research.manuscript.resources import Limits


@pytest.mark.parametrize("n,nu", [(20, 3), (256, 3), (257, 4)])
def test_boundary_selects_on_input_clause_count(n, nu):
    cutoff = n * nu
    for extra, branch in ((-1, "CLAUSE_NETWORK"), (0, "CLAUSE_NETWORK"), (1, "PARITY_QUERIES")):
        formula = cnf.Formula(n, ((1,),) * (cutoff + extra))
        result = cnf.count_manuscript(formula)
        assert result["status"] == "PASS_EXACT_COUNT"
        assert result["count"] == 1 << (n - 1)
        assert result["manuscript_clause_limit"] == cutoff
        assert result["manuscript_branch"] == branch
        assert result["declared_clause_count"] == cutoff + extra


def test_small_zero_and_budget_exhaustion():
    result = cnf.count_manuscript(cnf.Formula(0, ()))
    assert result["count"] == 1 and result["manuscript_branch"] == "BOUNDED_SIZE"
    assert result["manuscript_clause_limit"] is None
    assert cnf._manuscript_branch(19, 1000000) == ("BOUNDED_SIZE", None)
    for m in (60, 61):
        result = cnf.count_manuscript(cnf.Formula(20, ((1,),) * m), limits=Limits(max_work=1))
        assert result["status"] == "INCONCLUSIVE_RESOURCE_LIMIT" and "count" not in result


def test_source_gate_and_dimacs_cli(tmp_path, capsys):
    tools = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_sparse_dispatch.py"))
    source, proof = tools["CNF"].read_text(), tools["PROOF"].read_text()
    tools["verify"](source, proof)
    for before, after in (("if m <= n * nu:", "if m < n * nu:"),
                          ("m = len(formula.clauses)", "m = len(set(formula.clauses))")):
        with pytest.raises(ValueError):
            tools["verify"](source.replace(before, after), proof)
    path = tmp_path / "one.cnf"
    path.write_text("p cnf 20 1\n-1 0\n")
    cli.main(["count-manuscript", "--dimacs", str(path)])
    result = json.loads(capsys.readouterr().out)
    assert result["manuscript_branch"] == "CLAUSE_NETWORK"
    assert result["count"] == 1 << 19
