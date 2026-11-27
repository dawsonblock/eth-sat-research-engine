"""Check the source-linked arithmetic and the scalar work attributed to each branch."""
from collections import Counter
from pathlib import Path
import runpy

import pytest

from veritas.research.manuscript import children
from veritas.research.manuscript.cauchy import Kernel, Point, _crossing_inverse
from veritas.research.manuscript.children import PacketTensor
from veritas.research.manuscript.modes import Domain
from veritas.research.manuscript.packing import Layout, Packet
from veritas.research.manuscript.resources import Budget, Limits
from veritas.research.manuscript.ring import Ring


@pytest.mark.parametrize("precision", [1, 2, 3, 8, 9, 63, 64, 65, 127, 129])
def test_crossing_inverse_matches_extension_field_lift(precision):
    ring = Ring(precision, 0b1011, 2, Budget(Limits()))
    # Negative odd constant and nonzero even extension coordinates.
    unit = tuple(x & ring.mask for x in (-5, -2, 14))
    assert _crossing_inverse(ring, unit) == ring.inverse(unit)
    with pytest.raises(ArithmeticError, match="inverse failed"):
        _crossing_inverse(ring, ring.zero_scalar)


def test_masked_power_against_builtin():
    from veritas.research.manuscript.source_moment import _masked_power

    for p in (0, 1, 8, 64, 65, 129):
        modulus = 1 << p
        for base in (0, 1, -5, 10, modulus + 3):
            for exponent in (0, 1, 2, 5, 255, 257):
                assert _masked_power(base, exponent, modulus - 1) == pow(base, exponent, modulus)
        assert _masked_power(-5, -1, modulus - 1) == pow(-5, -1, modulus)


def record_method(monkeypatch, cls, name, counts):
    original = getattr(cls, name)

    def record(self, *args):
        counts[name] += 1
        return original(self, *args)

    monkeypatch.setattr(cls, name, record)


def test_cauchy_mode_scalar_work(monkeypatch):
    counts = Counter()
    for method in ("scalar_mul", "scalar_add", "scalar_sub"):
        record_method(monkeypatch, Ring, method, counts)
    for p in (1, 4, 9, 65):
        ring = Ring(p, 0b1011, 1, Budget(Limits()))
        L = 4
        zeta = tuple(x & ring.mask for x in (3, 1, 2))
        for t in (-2, 1):
            kernel = Kernel(Point(L, t, zeta, p, ring.f, ring.ell), ring)
            for b in (0, 1, 2, 7):
                counts.clear()
                kernel.mode_coefficient(0, 0, b)
                rounds = (p - 1).bit_length()
                pow_muls = b.bit_count() + max(0, b.bit_length() - 1)
                # Node and skipped root differ. The normalized factor is
                # needed at 2L-2 of the 2L-1 roots kept by value().
                value_muls = 1 + (2*L - 1) + (2*L - 2)
                assert counts == Counter(scalar_mul=value_muls + 4 + 2*rounds + pow_muls,
                                         scalar_add=1 + (2*L - 2), scalar_sub=rounds)


def test_mode_and_moment_work_before_packet_early_exits(monkeypatch):
    ring = Ring(7, 0b111, 2, Budget(Limits()))
    point = Point(2, -1, ring.one_scalar, ring.p, ring.f, ring.ell)
    layout = Layout(1, 2, {}, {}, (Packet(((0, 1),), 0, ((0, 0), (1, 1))),), 1, 0)
    domain = Domain(layout, point, ring.budget)
    # Two requested source moments vanish. Both run before the zero check.
    sourced = [j for j in range(domain.size) if domain.mode(j).source == 0][:2]
    target = next(j for j in range(domain.size) if domain.mode(j).target == 0)
    counts = Counter()
    original_moment = children.source_moment

    def moment(*args):
        counts["moment"] += 1
        return original_moment(*args)

    monkeypatch.setattr(children, "source_moment", moment)
    record_method(monkeypatch, Kernel, "__init__", counts)
    record_method(monkeypatch, Ring, "scalar_pow", counts)
    for infeasible in (True, False):
        counts.clear()
        beta = tuple(int(j in sourced or (infeasible and j == target)) for j in range(domain.size))
        tensor = PacketTensor(domain, beta, 0, 0, (), ((1, 0),))
        assert tensor.entry((0,), ring) == ring.zero
        assert counts == ({} if infeasible else {"moment": 2, "scalar_pow": 2})


def test_preparation_extractor_detects_drift(monkeypatch):
    scripts = Path(__file__).resolve().parents[1] / "scripts"
    monkeypatch.syspath_prepend(str(scripts))
    ex = runpy.run_path(str(scripts / "extract_packet_preparation.py"))
    children_src, kernel, ring = ((ex["SRC"] / name).read_text()
                                  for name in ("children.py", "cauchy.py", "ring.py"))
    render = ex["translate"]
    expected = ex["OUT"].read_text()
    assert render(children_src, kernel, ring) == expected
    assert render(children_src, kernel.replace("ring.scalar_sub(two,", "ring.scalar_mul(two,"), ring) != expected
    for old, new in (("!= ring.one_scalar", "== ring.one_scalar"),
                     ("(ring.p - 1).bit_length()", "ring.p.bit_length()")):
        with pytest.raises(ValueError):
            render(children_src, kernel.replace(old, new), ring)
    with pytest.raises(ValueError):
        render(children_src, kernel, ring.replace("if n: a = self.scalar_mul(a,a)", "if n > 1: a = self.scalar_mul(a,a)"))
