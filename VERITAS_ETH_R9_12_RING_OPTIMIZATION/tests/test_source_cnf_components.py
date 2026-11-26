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


def test_subdivided_chain_ports_have_prescribed_order_and_degree():
    for degree in range(1, 13):
        formula = cnf.Formula(degree + 2, tuple((1, k + 2) for k in range(degree)))
        encoded = cnf.encode(formula)
        network = encoded.network
        first_equality = degree
        width = max(1, degree - 2)
        chain_ids = list(range(first_equality, first_equality + width))
        if degree < 4:
            expected = [first_equality] * degree
        else:
            expected = [chain_ids[0]] * 2 + chain_ids[1:-1] + [chain_ids[-1]] * 2
        edges = network.edges()
        clauses = [v for v in network.vertices if type(v.tensor) is ClauseTensor]
        assert [edges[v.ports[0] ^ 1][0] for v in clauses] == expected
        for k, (left, right) in enumerate(zip(chain_ids, chain_ids[1:])):
            assert edges[2*k] == (left, k)
            assert edges[2*k+1] == (right, k)
        assert network.wires == 2 * (2*degree + max(0, degree-3))
        assert encoded.unused == 1


def test_source_gate_rejects_changed_chain_and_parser(monkeypatch):
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    monkeypatch.syspath_prepend(str(scripts))
    gate = runpy.run_path(str(scripts / "extract_cnf_chain.py"))
    sources = {name: (gate["PACKAGE"] / name).read_text() for name in gate["PINS"]}
    gate["check_callers"](sources)
    assert gate["extract"](sources["cnf.py"]) == gate["OUTPUT"].read_text()
    with pytest.raises(ValueError, match="_attachment"):
        gate["extract"](sources["cnf.py"].replace("occurrence - 1", "occurrence + 1"))
    for old, new in (("2*edge+1", "2*edge"), ("if header is None or current", "if header is None and current")):
        changed = sources["cnf.py"].replace(old, new)
        assert changed != sources["cnf.py"]
        with pytest.raises(ValueError, match="unreviewed"):
            gate["check_callers"]({**sources, "cnf.py": changed})
