from itertools import product
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

import pytest

from veritas.research.manuscript.child_wires import child_wire_ids
from veritas.research.manuscript.modes import Domain
from veritas.research.manuscript.resources import Budget, Limits


ROOT = Path(__file__).resolve().parents[1]


def test_extracted_loop_arithmetic_and_control(monkeypatch):
    monkeypatch.syspath_prepend(str(ROOT / "scripts"))
    extractor = run_path(str(ROOT / "scripts/extract_mode_iterator.py"))
    translate = extractor["translate"]
    source = extractor["SOURCE"].read_text()
    generated = extractor["OUTPUT"].read_text()
    assert translate(source) == generated
    assert translate(source.replace("used+=weight", "used+=1")) != generated
    for old, new in (("used+weight<", "used+weight<="), ("-1,-1", "-1,1"),
                     ("beta[j]=0", "beta[j]=1"), ("used-=beta[j]*weight", "used-=beta[j]//0"),
                     ("pair[1-bit]", "pair[bit]"), ("bit=(y0 >>", "bit=(1 >>"),
                     ("yield tuple(beta)", "yield beta")):
        with pytest.raises(ValueError):
            translate(source.replace(old, new))
    with pytest.raises(ValueError):
        translate(source + "\nDomain.tuples = lambda self: iter(())\n")
    checker = extractor["check_wire_ids"]
    wire_source = extractor["WIRES"].read_text()
    checker(wire_source)
    with pytest.raises(ValueError):
        checker(wire_source.replace('"row", "column"', '"column", "row"'))

    encoder = extractor["check_slot_encoder"]
    packed = extractor["PACKING"].read_text()
    encoder(packed)
    with pytest.raises(ValueError):
        encoder(packed.replace("bit = int(row_symbol > col_symbol)", "bit = int(row_symbol < col_symbol)"))

    moment = extractor["check_moment"]
    moment_source = extractor["MOMENT"].read_text()
    moment(moment_source)
    with pytest.raises(ValueError):
        moment(moment_source.replace("* bit", "+ bit"))

    point = extractor["check_point_traversal"]
    children = extractor["CHILDREN"].read_text()
    point(children)
    with pytest.raises(ValueError):
        point(children.replace("range(layout.r)", "range(layout.r-1)"))


@pytest.mark.parametrize("precision,active,strong", [(1, True, False), (4, False, False),
                                                      (3, True, False), (5, True, True)])
def test_source_stream_including_exhaustion(precision, active, strong):
    packet = SimpleNamespace(pattern=((0, int(active)),))
    layout = SimpleNamespace(packets=[packet], a=2, L=4)
    point = SimpleNamespace(precision=precision, coordinate=0, L=4)
    budget = Budget(Limits())
    domain = Domain(layout, point, budget, strong_weights=strong)
    weights = [domain.weight(j) for j in range(domain.size)]
    expected = [v for v in product(*(range(1 + (precision-1)//w) for w in weights))
                if sum(vv*w for vv, w in zip(v, weights)) < precision]
    assert list(domain.tuples()) == expected
    assert budget.tuples == len(expected)
    assert len(expected) <= budget.work <= len(expected)*(1+domain.size)


def test_child_ids_distinguish_parallel_occurrences_and_keep_port_order():
    owners = {(side, e): 0 for side in ("row", "column") for e in range(3)}
    groups = {("row", 0): 2, ("column", 0): 2}
    ids = child_wire_ids(3, groups, owners, 2)
    assert [ids["row", e] for e in (2, 0, 1)] == [2, 0, 1]
    assert [ids["column", e] for e in (1, 2, 0)] == [4, 5, 3]
    assert child_wire_ids(3, groups, owners, 0) == {}
