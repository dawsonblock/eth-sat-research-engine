"""Compare every grouped tensor contraction with its incidence-mask fiber."""
from collections import defaultdict
from itertools import product

import pytest

from veritas.research.manuscript.resources import Budget
from veritas.research.manuscript.sparse import idempotent_coefficients, normalize_system
from veritas.research.manuscript.sparse_query import _enumerate_arrays, build_network


@pytest.mark.parametrize("ell", [1, 2, 7])
def test_grouped_fibers(ell):
    # Variable 1 is fixed outside the branch; free variable 5 occurs nowhere.
    free = (0, 2, 3, 4, 5)
    modulus = 128
    system = normalize_system(6, [[[0], [2], [4]], [[0, 2], [3], [4]], [[2, 4], []]])
    digits = idempotent_coefficients(ell)
    rows, cols = ((0, 1), (2,)), (free[:3], free[3:])
    scopes = [set().union(*equation) for equation in system]
    incidences = [(i, v) for i, scope in enumerate(scopes) for v in sorted(scope)]

    def multiply(left, right):
        return tuple(sum(left[i] * right[j-i] for i in range(j+1)) % modulus
                     for j in range(ell))

    def coefficient(eq, chosen):
        result = [0] * ell
        for bits in product((False, True), repeat=len(chosen)):
            subset = {v for v, keep in zip(chosen, bits) if keep}
            y = sum(m <= subset for m in eq)
            sign = (-1) ** (len(chosen) - len(subset))
            for j, (a, b) in enumerate(digits):
                result[j] += sign * (a+b*y) * (y*(y-1))**j
        return result

    zero = (0,) * ell
    def add(left, right):
        return tuple((a+b) % modulus for a, b in zip(left, right))

    fibers = defaultdict(lambda: zero)
    for flags in product((False, True), repeat=len(incidences)):
        picked = [pair for pair, keep in zip(incidences, flags) if keep]
        d = tuple(tuple(sum(i in row and v in col for i, v in picked) for col in cols)
                  for row in rows)
        unused = len(free) - len({v for _, v in picked})
        weight = (2**unused,) + zero[1:]
        for i, eq in enumerate(system):
            weight = multiply(weight, coefficient(eq, [v for j, v in picked if j == i]))
        fibers[d] = add(fibers[d], weight)

    k = max(len(m) for eq in system for m in eq)
    cap = k * (len(system) + 2*(ell-1))
    budget = Budget()
    admitted = [d for d in sorted(fibers) if sum(map(sum, d)) <= cap]
    assert list(_enumerate_arrays(system, rows, cols, k, ell, budget)) == admitted
    assert all(value == zero for d, value in fibers.items() if d not in admitted)

    for d in admitted:
        net = build_network(6, system, d, modulus, ell, digits, 2, free, budget)
        total = zero
        for word in product((0, 1), repeat=net.wires):
            value = (1,) + zero[1:]
            for vertex in net.vertices:
                bits = tuple(word[j] for j in vertex.ports)
                value = multiply(value, vertex.tensor.evaluate(bits, budget))
            total = add(total, value)
        assert total == fibers[d], d
