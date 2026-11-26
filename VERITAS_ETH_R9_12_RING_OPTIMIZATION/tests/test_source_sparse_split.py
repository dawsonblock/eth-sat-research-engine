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


def test_selector_and_stack_source_drift():
    tool = runpy.run_path(str(Path(__file__).resolve().parents[1] / "scripts/extract_sparse_split.py"))
    source, proof = tool["SOURCE"].read_text(), tool["PROOF"].read_text()
    parameter = tool["PARAMETER"].read_text()
    tool["verify_parameter"](parameter)
    with pytest.raises(ValueError):
        tool["verify_parameter"](parameter.replace("(4*cost k M*M-1).size", "(4*cost k M*M).size"))
    model = tool["TRAVERSAL"].read_text()
    tool["verify_traversal"](model)
    with pytest.raises(ValueError):
        tool["verify_traversal"](model.replace("splitB S c H::splitA S c H::tail", "splitA S c H::splitB S c H::tail"))
    for before, after in [
        (" >= M ** ", " > M ** "),
        ("(4 * C * M - 1).bit_length()", "(4 * C * M).bit_length()"),
        ("range(c - 1, 0, -1)", "range(1, c)"),
        ("stack.extend((child_a, child_b))", "stack.extend((child_b, child_a))"),
        ("formula = stack.pop()", "formula = stack.pop(0)"),
    ]:
        assert source.count(before) == 1
        with pytest.raises(ValueError):
            tool["verify"](source.replace(before, after), proof)


def test_streamed_leaves_partition_and_bound_original_variables():
    from veritas.research.manuscript.sparsify import (
        _find_violation, occurrence_bound, select_M, sparsification_leaves,
    )

    # Two independent cores each sit exactly on the selection threshold.
    clauses = [(1, j) for j in range(3, 7)] + [(-2, j) for j in range(3, 7)]
    clauses += [(1, 3, 3), (1, -1), (1, 3)]
    budget = Budget()
    parameter = select_M(2, 100, 1, budget)
    assert parameter == 4
    stack = [normalize_antichain(clauses)]
    literal_count = lambda formula: sum(map(len, formula))
    root_mass = literal_count(stack[0])
    expected = []
    while stack:
        assert len(stack) <= root_mass + 1
        assert sum(map(literal_count, stack)) <= (root_mass + 1) * root_mass
        current = stack.pop()
        choice = _find_violation(current, parameter, budget)
        if choice is None:
            expected.append(current)
        else:
            children = _children(current, *choice, budget)
            assert all(literal_count(child) < literal_count(current) for child in children)
            stack.extend(children)
    actual = list(sparsification_leaves(clauses, 2, 100, 1))
    assert actual == expected and len(actual) >= 3
    for tree_leaf in actual:
        for i in range(1, 8):
            assert sum(i in c or -i in c for c in tree_leaf) <= occurrence_bound(2, parameter)
    for bits in product([False, True], repeat=7):
        def satisfies(formula):
            return all(any(bits[abs(z) - 1] == (z > 0) for z in c) for c in formula)
        assert sum(map(satisfies, actual)) == int(satisfies(clauses))
