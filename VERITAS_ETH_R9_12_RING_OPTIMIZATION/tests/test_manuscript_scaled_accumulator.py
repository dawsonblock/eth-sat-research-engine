from fractions import Fraction
from types import SimpleNamespace

import pytest

from veritas.research.manuscript.recovery import ScaledAccumulator
from veritas.research.manuscript.resources import Budget


@pytest.mark.parametrize("precision,guard", [(1, 0), (1, 12), (17, 5), (83, 31)])
def test_scaled_sum_matches_fraction_coordinates(precision, guard):
    budget = Budget()
    ring = SimpleNamespace(p=precision, ell=2, e=2, budget=budget)
    acc = ScaledAccumulator(ring, guard)
    odd = 3**105
    w = Fraction(-7, odd * 2**guard)
    values = ((2**150 + 1, 7), (8, 2**130))
    other = ((5, 9), (0, 31))
    terms = [(w, values), (Fraction(11, 17), other), (Fraction(5, 13) - w, values)]
    for weight, coordinate in terms:
        acc.add(weight, coordinate, budget)
        assert all(0 <= x < (1 << (precision+guard)) for row in acc.totals for x in row)
    modulus = 1 << precision
    def reference(i, j):
        value = sum(weight * x[i][j] for weight, x in terms)
        return value.numerator * pow(value.denominator, -1, modulus) % modulus
    assert acc.result() == tuple(tuple(reference(i, j) for j in range(2)) for i in range(2))


def test_rejects_residual_denominator_and_guard_overflow():
    budget = Budget()
    ring = SimpleNamespace(p=4, ell=1, e=1, budget=budget)
    acc = ScaledAccumulator(ring, 2)
    acc.add(Fraction(1, 4), ((1,),), budget)
    with pytest.raises(ArithmeticError, match="nonintegral"):
        acc.result()
    with pytest.raises(ArithmeticError, match="exceeds accumulator"):
        acc.add(Fraction(1, 8), ((1,),), budget)
    acc.add(Fraction(-1, 4), ((1,),), budget)
    assert acc.result() == ((0,),)
