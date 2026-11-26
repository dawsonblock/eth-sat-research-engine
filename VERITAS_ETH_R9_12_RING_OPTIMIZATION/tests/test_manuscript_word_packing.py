from collections import Counter
from itertools import product
from pathlib import Path
from runpy import run_path

import pytest

from veritas.research.eth_packing_v26.expectation import expected_sq_load_scaled
from veritas.research.eth_packing_v26.packet_bijection import decode_packet_address, PacketAddress
from veritas.research.manuscript import packing
from veritas.research.manuscript.model import Network, Vertex, DenseTensor
from veritas.research.manuscript.resources import Budget, Limits
from veritas.research.manuscript.word_packing import best_word, score


def test_whole_word_score_is_average_over_all_completions():
    edges = [(0, 0), (0, 0), (0, 1), (1, 0)]
    words = tuple(product(range(2), repeat=2))
    for fixed in range(5):
        known = words[:fixed]
        rows = dict(zip(range(2), known[:2]))
        cols = dict(zip(range(2), known[2:]))
        n = 4-fixed
        total = 0
        for suffix in product(words, repeat=n):
            values = known+suffix
            loads = Counter((values[u], values[2+v]) for u, v in edges)
            total += sum(x*x for x in loads.values())
        budget = Budget(Limits())
        assert score(edges, rows, cols, len(words), budget)*len(words)**n == total*len(words)**2
        assert budget.work == 6


def test_packing_uses_same_label_choices_and_wire_addresses(monkeypatch):
    def tensor(n):
        return DenseTensor(n, 2, tuple((1,) for _ in range(1 << n)))
    vertices = [Vertex(side, i, ports, tensor(len(ports))) for side, blocks in (
        ('row', ((0, 1, 2), (3,), ())), ('column', ((0, 1, 3), (2,), ())))
        for i, ports in enumerate(blocks)]
    graph = Network(4, tuple(vertices))
    budget = Budget(Limits())
    real = packing.construct(graph, 2, 3, budget, r=2, require_bounds=False)
    pairs = graph.wires * (graph.wires - 1) // 2
    incident = sum(bool(v.ports) for v in graph.vertices)
    assert budget.work == pairs + incident * 4 * (1 + pairs) + len(real.packets)

    def legacy(edges, rows, cols, q, budget):
        assert q == 4
        assigned = {(side, v, j): x for side, table in (('R', rows), ('C', cols))
                    for v, word in table.items() for j, x in enumerate(word)}
        return expected_sq_load_scaled(edges, assigned, 2, 2, budget)

    monkeypatch.setattr(packing, 'word_score', legacy)
    assert packing.construct(graph, 2, 3, Budget(Limits()), r=2, require_bounds=False) == real
    seen = []
    ranks = Counter()
    offsets = []
    for u, v in graph.edges():
        key = (real.rows[u], real.columns[v])
        offsets.append(ranks[key])
        ranks[key] += 1
    for packet in real.packets:
        for slot, e in packet.slots:
            decoded = decode_packet_address(PacketAddress(packet.pattern, packet.index, slot),
                                            radix=2, width=2, padded_height=real.padded_height)
            u, v = graph.edges()[e]
            assert (decoded.row, decoded.column, decoded.offset) == (real.rows[u], real.columns[v], offsets[e])
            seen.append(e)
    assert sorted(seen) == list(range(graph.wires))


def test_minimum_keeps_first_tie_and_scores_each_word_once():
    calls = []
    def evaluate(w):
        calls.append(w)
        return (7, 2, 4, 2)[w]
    assert best_word(iter(range(4)), evaluate) == (1, 2)
    assert calls == list(range(4))


def test_packing_source_gate(monkeypatch):
    root = Path(__file__).resolve().parents[1]
    monkeypatch.syspath_prepend(str(root / 'scripts'))
    gate = run_path(str(root / 'scripts/extract_word_packing.py'))
    source = gate['SOURCE'].read_text()
    expected = gate['OUTPUT'].read_text()
    translate = gate['translate']
    assert translate(source) == expected
    assert translate(source.replace('2 * agreement', '3 * agreement')) != expected
    for before, after in [('range(index)', 'range(index+1)'), ('trial < best_score', 'trial <= best_score'),
                          ('first == second', 'first != second')]:
        with pytest.raises(ValueError):
            translate(source.replace(before, after))
    pack = gate['PACKER'].read_text()
    gate['check_packer'](pack)
    with pytest.raises(ValueError):
        gate['check_packer'](pack.replace('height >> equal', 'height >> (equal+1)'))
    with pytest.raises(ValueError):
        gate['check_packer'](pack.replace('initial=score', 'initial=score\n    edges=edges[:1]'))

    for before, after in (
        ("(address.slot,e)", "(address.slot ^ 1,e)"),
        ("tuple(sorted(occupied.get((pattern, index), ())))", "tuple(occupied.get((pattern,index), ()))"),
        ("    index: int\n    slots:", "    misplaced: int\n    slots:"),
    ):
        # Preserve wire coverage while tampering with the numerical slot or record interpretation.
        assert before in pack
        with pytest.raises(ValueError):
            gate['check_packer'](pack.replace(before, after))
    encoding = run_path(str(root / 'scripts/extract_mode_iterator.py'))
    raw = encoding['PACKING'].read_text()
    encoding['check_slot_encoder'](raw)
    with pytest.raises(ValueError):
        encoding['check_slot_encoder'](raw.replace("    packet: int\n    slot: int", "    slot: int\n    packet: int"))
    network = (gate['PACKER'].parent / "model.py").read_text()
    gate['check_network'](network)
    for before, after in (
        ("len(owners)!=2*self.wires", "len(owners)<self.wires"),
        ("(ends['row'][e],ends['column'][e])", "(ends['column'][e],ends['row'][e])"),
    ):
        assert before in network
        with pytest.raises(ValueError):
            gate['check_network'](network.replace(before, after))
