from dataclasses import replace
from pathlib import Path
import runpy

import pytest

from veritas.research.manuscript import cnf
from veritas.research.manuscript.cnf_components import check_components
from veritas.research.manuscript.model import ClauseTensor, Network
from veritas.research.manuscript.resources import Budget


@pytest.mark.parametrize("formula,D,expected", [
    (cnf.Formula(0, ()), 0, 1),
    (cnf.Formula(2, ((),)), 1, 0),
    (cnf.Formula(4, ((1, 1), (1, -1), (-2, 3))), 1, 6),
    (cnf.Formula(2, ((1, 2), (1, 2), (1, 2), (1, 2))), 2, 3),
])
def test_checked_density_counts(formula, D, expected):
    answer = cnf.count_fixed_density(formula, max_density=D)
    assert answer["count"] == expected
    assert answer["fixed_density_bound_checked"] and not answer["fixed_density_bound_assumed"]
    assert answer["declared_clause_count"] == len(formula.clauses)


def test_density_checks_original_input_and_existing_callers():
    formula = cnf.Formula(1, ((1, -1), (1, -1)))
    with pytest.raises(ValueError, match="density bound"):
        cnf.count_fixed_density(formula, max_density=1)
    assert cnf.count_fixed_density(formula)["count"] == 2


def test_equality_components_bind_every_clause_occurrence():
    formula = cnf.Formula(6, ((1, 2), (-1, 3), (1, 4), (-1, 5), (1, -2))).normalize(Budget())
    enc = cnf.encode(formula)
    assert check_components(formula, enc, Budget()) == 5
    with pytest.raises(ArithmeticError, match="unused"):
        check_components(formula, replace(enc, unused=0), Budget())
    rows = list(enc.network.vertices)
    row = rows[0]
    rows[0] = replace(row, ports=tuple(reversed(row.ports)))
    with pytest.raises(ArithmeticError, match="equality components"):
        check_components(formula, replace(enc, network=Network(enc.network.wires, tuple(rows))), Budget())
    rows[0] = replace(row, tensor=ClauseTensor(tuple(not x for x in row.tensor.positive), enc.precision))
    with pytest.raises(ArithmeticError, match="polarity"):
        check_components(formula, replace(enc, network=Network(enc.network.wires, tuple(rows))), Budget())


def test_count_readback_source_and_no_wrap():
    tools = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_cnf_recovery.py"))
    source, proof = tools["SOURCE"].read_text(), tools["PROOF"].read_text()
    tools["verify"](source, proof)
    with pytest.raises(ValueError):
        tools["verify"](source.replace("word << unused", "unused << word"), proof)
    for n in range(7):
        for used in range(n + 1):
            for count in range((1 << used) + 1):
                assert cnf.recover_count(count, n - used, n + 1) == count * 2 ** (n - used)


def test_declared_variables_survive_normalization_and_source_gate_rejects_drift():
    tools = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_cnf_recovery.py"))
    source = tools["SOURCE"].read_text()
    model = tools["PROOF"].with_name("SourceCNFNormalize.lean").read_text()
    tools["verify_normalize"](source, model)
    with pytest.raises(ValueError):
        tools["verify_normalize"](source.replace("if any(-x in terms", "if all(-x in terms"), model)
    with pytest.raises(ValueError):
        tools["verify_normalize"](source, model.replace("else if terms = ∅ then {∅}", "else if terms = ∅ then acc"))
    formula = cnf.Formula(3, ((1, 1), (2, -2), (1,), (3, -3)))
    normalized = formula.normalize(Budget())
    assert normalized == cnf.Formula(3, ((1,),))
    assert cnf.count_fixed_density(formula, max_density=2)["count"] == 4
