"""Observe the source child and its entries with independently chosen port words."""
from pathlib import Path
import runpy

import pytest

from veritas.research.manuscript.cauchy import Point
from veritas.research.manuscript.children import child
from veritas.research.manuscript.model import DenseTensor, Network, Vertex
from veritas.research.manuscript.modes import Domain
from veritas.research.manuscript.packing import Layout, Packet
from veritas.research.manuscript.resources import Budget, Limits
from veritas.research.manuscript.ring import Ring


def test_parallel_wires_preserve_asymmetric_tables_and_padded_packets():
    budget = Budget(Limits())
    ring = Ring(3, 0b111, 1, budget)
    asymmetric = DenseTensor(2, 3, ((0,), (1,), (2,), (3,)))
    graph = Network(2, (
        Vertex("column", 17, (0, 1), asymmetric),
        Vertex("row", 4, (1, 0), asymmetric),
    ))
    layout = Layout(1, 2, {4: (0,)}, {17: (0,)}, (
        Packet(((0, 0),), 0, ((0, 1), (1, 0))),
        Packet(((0, 1),), 0, ()),
    ), 2, 0)
    point = Point(2, -1, ring.zero_scalar, ring.p, ring.f, ring.ell)
    domain = Domain(layout, point, budget)
    zero = (0,) * domain.size
    built = child(graph, layout, domain, zero, 0, require_bounds=False)

    assert built.wires == 4
    inherited_column, inherited_row, packet, empty = built.vertices
    assert inherited_column.ports == (2, 3)
    assert inherited_row.ports == (1, 0)
    assert packet.ports == (1, 0, 3, 2)
    assert empty.ports == ()
    assignment = (1, 0, 1, 0)
    higher = ring.at_precision(7)
    for vertex, value in ((inherited_column, 1), (inherited_row, 2)):
        bits = tuple(assignment[e] for e in vertex.ports)
        assert vertex.tensor.entry(bits, higher) == higher.integer(value)
    assert empty.tensor.entry((), higher) == higher.one
    for index in range(domain.size):
        beta = tuple(int(j == index) for j in range(domain.size))
        for group in (0, 1):
            empty = child(graph, layout, domain, beta, group, require_bounds=False).vertices[-1]
            assert empty.tensor.entry((), higher) == higher.zero


def test_preflight_translation_detects_control_and_arithmetic_changes():
    root = Path(__file__).resolve().parents[1]
    check = runpy.run_path(str(root / "scripts/extract_preflight.py"))
    source = check["SOURCE"].read_text()
    original = check["OUTPUT"].read_text()
    translate = check["translate"]
    assert translate(source) == original
    for old, new in (("largest //= 8", "largest //= 16"),
                     ("self.leaf_wires+1, depth", "self.leaf_wires+2, depth"),
                     ("largest*((2 << a)-1)+1", "largest*((2 << a)-1)")):
        assert translate(source.replace(old, new)) != original
    with pytest.raises(ValueError):
        translate(source.replace("largest //= 8", "return True"))


def test_child_layout_and_entry_extraction_reject_semantic_changes(monkeypatch):
    root = Path(__file__).resolve().parents[1]
    monkeypatch.syspath_prepend(str(root / "scripts"))
    layout = runpy.run_path(str(root / "scripts/extract_child_layout.py"))
    packet = runpy.run_path(str(root / "scripts/extract_entry.py"))
    iterator = runpy.run_path(str(root / "scripts/extract_mode_iterator.py"))
    source = packet["SOURCE"].read_text()
    wires = (layout["SOURCE"] / "child_wires.py").read_text()
    assert layout["render"](wires, source) == layout["OUTPUT"].read_text()
    assert layout["render"](wires.replace('("row", "column")', '("column", "row")'), source) != layout["OUTPUT"].read_text()
    with pytest.raises(ValueError):
        layout["render"](wires, source.replace("for e in vertex.ports),vertex.tensor",
                                                "for e in reversed(vertex.ports)),vertex.tensor"))
    for old, new in (("word[pivot] >= word[pivot + 1]", "word[pivot] > word[pivot + 1]"),
                     ("left += 1", "left += 2"),
                     ("_histogram_words(len(self.rows), wanted)", "_histogram_words(len(self.rows), ())")):
        assert old in source
        with pytest.raises(ValueError, match="control flow"):
            packet["translate"](source.replace(old, new))
    with pytest.raises(ValueError):
        iterator["check_point_traversal"](source.replace("for group in range(layout.r):",
                                                        "for group in range(layout.r-1):"))
