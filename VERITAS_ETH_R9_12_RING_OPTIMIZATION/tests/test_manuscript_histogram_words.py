from fractions import Fraction
from itertools import product
from math import factorial, prod

from veritas.research.manuscript.cauchy import Point
from veritas.research.manuscript.children import PacketTensor, _histogram_words
from veritas.research.manuscript.modes import Domain
from veritas.research.manuscript.packing import Layout, Packet
from veritas.research.manuscript.resources import Budget, Limits
from veritas.research.manuscript.ring import Ring


def test_histogram_stream_matches_cartesian_words_and_multinomial():
    for rows in range(6):
        for modes in range(4):
            by_histogram = {}
            for word in product(range(modes + 1), repeat=rows):
                powers = tuple(word.count(j + 1) for j in range(modes))
                by_histogram.setdefault(powers, []).append(word)
            for powers, expected in by_histogram.items():
                words = list(_histogram_words(rows, powers))
                assert words == expected
                counts = (rows - sum(powers), *powers)
                assert len(words) == factorial(rows) // prod(map(factorial, counts))
            assert list(_histogram_words(rows, (rows + 1,))) == []


def test_long_sparse_word_stream_starts_without_recursion():
    words = _histogram_words(2048, (1,))
    first, second = next(words), next(words)
    assert first == (0,) * 2047 + (1,)
    assert second == (0,) * 2046 + (1, 0)


def test_32_row_packet_entry_against_integer_cauchy_product():
    width, precision = 64, 19
    budget = Budget(Limits(max_work=200_000))
    ring = Ring(precision, 0b11, 2, budget)
    point = Point(width, 1, ring.one_scalar, precision, ring.f, ring.ell)
    rows = tuple((2*i, i) for i in range(32))
    layout = Layout(6, 2, {}, {}, (Packet(((0, 1),) * 6, 0, rows),), 1, 0)
    domain = Domain(layout, point, budget)
    tensor = PacketTensor(domain, (1,) + (0,) * (domain.size - 1), 0, 0, rows, ())

    # For zero row bits the requested linear coefficient is -sum_x W_x0.
    # Evaluate the defining rational polynomials directly at T=t+2L*z.
    T = point.t + 2*width
    derivative = -factorial(width) * factorial(width - 1)
    value = -sum(Fraction(prod(T-root for root in range(-width, width) if root != -slot),
                          derivative) for slot, _ in rows)
    modulus = 1 << precision
    expected = value.numerator * pow(value.denominator, -1, modulus) % modulus
    assert expected != 0
    higher = ring.at_precision(precision + 5)
    assert tensor.entry((0,) * len(rows), higher) == higher.integer(expected)
