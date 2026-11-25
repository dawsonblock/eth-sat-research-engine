"""Differential checks at the machine-word boundary and at recursive precision."""
import random

import pytest

from veritas.research.manuscript import ring as arithmetic
from veritas.research.manuscript.resources import Budget, Limits, ResourceLimit

native = pytest.importorskip("veritas.research.manuscript._ring_cpp")


@pytest.mark.parametrize("p", (1, 31, 63, 64, 65, 127, 256, 4097))
def test_native_products(p, monkeypatch):
    rng = random.Random(p)
    for f in (3, 0b10011, 0b100011011):
        budget = Budget(Limits())
        ring = arithmetic.Ring(p, f, 1, budget)
        for _ in range(12):
            # Newton lifting also passes inputs wider than the current modulus.
            a, b = (tuple(rng.getrandbits(p + 47) * rng.choice((-1, 0, 1))
                          for _ in range(ring.e)) for _ in range(2))
            monkeypatch.setattr(arithmetic, "_native_mul", None)
            expected = ring.scalar_mul(a, b)
            monkeypatch.setattr(arithmetic, "_native_mul", native.scalar_mul)
            assert ring.scalar_mul(a, b) == expected
        assert budget.work == 24 * 2 * ring.e**2


def test_native_respects_work_refusal(monkeypatch):
    def unexpected(*args):
        pytest.fail("entered native arithmetic after budget exhaustion")

    monkeypatch.setattr(arithmetic, "_native_mul", unexpected)
    ring = arithmetic.Ring(65, 19, 2, Budget(Limits(max_work=31)))
    with pytest.raises(ResourceLimit):
        ring.scalar_mul(ring.one_scalar, ring.one_scalar)


def test_native_argument_validation():
    for a, b, bits, p in [((1,), (1, 2), (1,), 7), ((), (), (), 7),
                          ((1,), (1,), (2,), 7), ((1,), (1,), (1,), 0)]:
        with pytest.raises(ValueError):
            native.scalar_mul(a, b, bits, p)
    with pytest.raises(TypeError):
        native.scalar_mul((object(),), (1,), (1,), 65)


def test_compiled_source_matches_packaged_source():
    from hashlib import sha256
    from importlib.resources import files

    source = files(arithmetic.__package__).joinpath("_ring_cpp.cpp").read_bytes()
    assert native.source_sha256 == sha256(source).hexdigest()


def test_loader_refuses_stale_binary(monkeypatch):
    monkeypatch.setenv("VERITAS_RING_BACKEND", "cpp")
    monkeypatch.setattr(native, "source_sha256", "0" * 64)
    with pytest.raises(ImportError, match="binary and packaged C\\+\\+ source differ"):
        arithmetic._select_native_multiplier()


def test_native_index_extraction_detects_drift():
    from pathlib import Path
    import runpy

    root = Path(__file__).resolve().parents[1]
    extractor = runpy.run_path(str(root / "scripts/extract_native_product.py"))
    source = extractor["SOURCE"].read_text()
    expected = extractor["OUTPUT"].read_text()
    translate = extractor["translate"]
    assert translate(source) == expected
    assert translate(source.replace("product[i + j]", "product[i * j]")) != expected
    with pytest.raises(ValueError, match="control flow"):
        translate(source.replace("if (top == 0)", "if (top != 0)"))
