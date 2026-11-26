from fractions import Fraction
from itertools import product
from math import comb,factorial
from types import MappingProxyType
import random
import pytest

from veritas.research.manuscript.resources import Budget,Limits
from veritas.research.manuscript.parameters import Schedule,hermite_nodes,ceil_root
from veritas.research.manuscript.ring import Ring,choose_polynomial
from veritas.research.manuscript.model import DenseTensor,Vertex,Network,direct
from veritas.research.manuscript.packing import Layout,Packet,construct
from veritas.research.manuscript.cauchy import Point,Kernel
from veritas.research.manuscript.modes import Domain
from veritas.research.manuscript.children import point_contraction,child
from veritas.research.manuscript.recovery import recover
from veritas.research.manuscript.executor import contract
from veritas.research.eth_arithmetic.extension_ring import ExtensionRing


def budget():return Budget(Limits(500_000_000,180,2_000_000,1_000_000))


def shifted_kernel_coefficients(L,t,x,y):
    """Independent rational polynomial multiplication in T, then binomial shift."""
    coefficients=[Fraction(1)]
    for root in range(-L,L):
        if root==y-x:continue
        nxt=[Fraction(0)]*(len(coefficients)+1)
        for j,c in enumerate(coefficients):nxt[j]-=root*c;nxt[j+1]+=c
        coefficients=nxt
    denominator=(-1)**(L-1)*factorial(L)*factorial(L-1)
    return [sum(c*comb(j,k)*t**(j-k)*(2*L)**k for j,c in enumerate(coefficients) if j>=k)/denominator
            for k in range(len(coefficients))]


def rational_evaluate(coefficients,z,ring):
    out=ring.zero
    for c in reversed(coefficients):
        assert c.denominator&1
        value=c.numerator*pow(c.denominator,-1,ring.modulus)%ring.modulus
        out=ring.add(ring.mul(out,z),ring.elem([value]))
    return out


def packet_example(a=3,p=6,ell=2):
    # Two real slots in the same directed class; bit 2 encodes copies and the
    # active group coordinate is bit 1. Positive geometric exponents survive.
    rows=DenseTensor(2,3,((1,2),(3,1),(2,4),(5,6)) if ell==2 else ((1,),(3,),(2,),(5,)))
    cols=DenseTensor(2,3,((2,3),(1,5),(6,1),(4,2)) if ell==2 else ((2,),(1,),(6,),(4,)))
    network=Network(2,(Vertex('row',0,(0,1),rows),Vertex('column',0,(0,1),cols)))
    layout=Layout(a,2,MappingProxyType({0:(0,0,0)}),MappingProxyType({0:(0,1,0)}),
                  (Packet(((0,0),(0,1),(0,0)),0,((0,0),(4,1))),),8,0)
    point=Point(8,2,(0,1),p,7,ell)
    return network,layout,point


def independent_half_edges(network,point):
    old=ExtensionRing(point.precision,point.f)
    L=point.L;slots=(0,4);ell=point.ell
    w={(x,y):rational_evaluate(shifted_kernel_coefficients(L,point.t,x,y),point.zeta,old) for x in slots for y in slots}
    zero=(old.zero,)*ell
    def mul(a,b):return tuple(sum_ext(old,[old.mul(a[j],b[k-j]) for j in range(k+1)]) for k in range(ell))
    total=list(zero)
    for ys in product((0,1),repeat=2):
        for xs in product((0,1),repeat=2):
            tensor=[]
            for v,bits in zip(network.vertices,(ys,xs)):
                tensor.append(tuple(old.elem([c]) for c in v.tensor.values[sum(x<<j for j,x in enumerate(bits))]))
            term=mul(*tensor)
            for x,bit in zip(slots,ys):
                linear=sum_ext(old,[w[x,y] for y,b in zip(slots,xs) if b])
                factor=linear if bit else old.sub(old.one,linear)
                term=tuple(old.mul(c,factor) for c in term)
            total=[old.add(a,b) for a,b in zip(total,term)]
    return tuple(total)


def sum_ext(ring,values):
    out=ring.zero
    for value in values:out=ring.add(out,value)
    return out


def test_source_schedule_and_non_power_size_thresholds():
    for n in range(2,100):
        d=Schedule(n).delta
        assert (d-1)**10<n**9<=d**10
    s=Schedule(1 << 2_000_000)
    assert [s.at(d) for d in range(4)]==[(30,15),(44,7),(50,3),(52,1)]
    assert s.admits_recursive_regime()
    assert s.at(10**8)==(52,0)
    assert not Schedule(100).admits_recursive_regime()


@pytest.mark.parametrize('p',[1,17,257])
def test_extension_and_truncation_against_separate_arithmetic(p):
    b=budget();ring=Ring(p,11,3,b);old=ExtensionRing(p,11);rng=random.Random(p)
    for _ in range(8):
        a=tuple(rng.randrange(1 << p) for _ in range(3));c=tuple(rng.randrange(1 << p) for _ in range(3))
        assert ring.scalar_mul(a,c)==old.mul(a,c)
        if any(x&1 for x in a):assert ring.inverse(a)==old.inverse(a)
        x=(a,c,a);y=(c,a,c)
        assert ring.mul(x,y)==tuple(sum_ext(old,[old.mul(x[j],y[k-j]) for j in range(k+1)]) for k in range(3))


def test_full_mode_domain_and_packet_identity_including_empty_sources():
    network,layout,point=packet_example();b=budget();r=Ring(point.precision,point.f,point.ell,b)
    domain=Domain(layout,point,b)
    tuples=list(domain.tuples())
    assert len(tuples)==domain.count()==len(set(tuples))
    assert tuples==sorted(tuples)
    assert any(max(beta)>1 for beta in tuples)
    assert any(domain.mode(j).exponent>0 and n for beta in tuples for j,n in enumerate(beta))
    result=point_contraction(network,layout,domain,r,lambda graph,p:direct(graph,Ring(p,point.f,point.ell,b)),require_bounds=False)
    assert result==independent_half_edges(network,point)


def test_packet_entries_keep_creation_representatives_when_precision_increases():
    network,layout,point=packet_example();b=budget();domain=Domain(layout,point,b)
    beta=[0]*domain.size;beta[0]=1
    graph=child(network,layout,domain,tuple(beta),0,require_bounds=False)
    recipe=next(v.tensor for v in graph.vertices if v.side=='column')
    old=Ring(point.precision,point.f,point.ell,b);higher=Ring(point.precision+7,point.f,point.ell,b)
    for bits in product((0,1),repeat=recipe.arity):
        assert recipe.entry(bits,old)==recipe.entry(bits,higher)


@pytest.mark.parametrize('a,u,M',[(1,1,1),(3,2,2),(4,1,1)])
def test_full_hermite_recovery_with_nonunit_node_differences(a,u,M):
    b=budget();degree=M*((2 << a)-1);e=(degree+1).bit_length();f=choose_polynomial(e,b)
    target=Ring(7,f,2,b);L=1 << a
    def evaluate(node,z,ring):
        old=ExtensionRing(node.precision,f,max_precision_bits=65536)
        value=rational_evaluate(shifted_kernel_coefficients(L,node.t,0,0),z,old)
        return value,old.add(old.mul(old.elem([3]),value),old.elem([2]))
    result=recover(M,a,u,target,evaluate)
    assert result==(target.scalar(1),target.scalar(5))
    assert len({n.precision for n in hermite_nodes(M,a,u,7)})==u


def test_whole_label_packing_retains_padded_empty_packets():
    tensor=DenseTensor(1,3,((1,),(2,)))
    net=Network(3,tuple(Vertex(side,j,(j,),tensor) for side in ('row','column') for j in range(3)))
    b=budget();packing=construct(net,1,1,b,r=2,require_bounds=False)
    assert len(packing.packets)==(2**2)*packing.padded_height//2
    real=[edge for packet in packing.packets for _,edge in packet.slots]
    assert sorted(real)==list(range(3))
    assert any(not p.slots for p in packing.packets)


def test_connected_source_executor_uses_exact_leaf_rule_and_fails_closed():
    t=DenseTensor(2,3,((1,2),(3,1),(2,4),(5,6)))
    net=Network(4,(Vertex('row',0,(0,1),t),Vertex('row',1,(2,3),t),
        Vertex('column',0,(1,2),t),Vertex('column',1,(3,0),t)))
    result=contract(net,s=2,precision=3,ell=2,size_constant=2)
    assert result['status']=='PASS_MANUSCRIPT_CONSTRUCTION_EXECUTION'
    assert result['route']=='SOURCE_DIRECT_RANGE' and result['parameters']['leaf_threshold']==2
    # Integer polynomial oracle, independently summing the original four bits.
    expected=[0,0]
    for bits in product((0,1),repeat=4):
        term=[1,0]
        for v in net.vertices:
            value=v.tensor.values[sum(bits[e]<<j for j,e in enumerate(v.ports))]
            term=[term[0]*value[0],term[0]*value[1]+term[1]*value[0]]
        expected=[(x+y)%8 for x,y in zip(expected,term)]
    assert [row[0] for row in result['result']]==expected
    refused=contract(net,s=2,precision=3,ell=2,size_constant=2,limits=Limits(max_work=1))
    assert refused['status']=='INCONCLUSIVE_RESOURCE_LIMIT' and 'result' not in refused


def test_stronger_crossing_weight_keeps_exact_point_contraction():
    network, layout, point = packet_example()
    b = budget()
    ring = Ring(point.precision, point.f, point.ell, b)
    domain = Domain(layout, point, b, strong_weights=True)
    assert domain.first_weight == 3
    assert sum(1 for _ in domain.tuples()) == domain.count() < Domain(layout, point, b).count()
    assert point_contraction(network, layout, domain, ring, lambda graph, p:
        direct(graph, Ring(p, point.f, point.ell, b)), require_bounds=False) == independent_half_edges(network, point)


def test_precision_reuse_preserves_budget_and_validation(monkeypatch):
    from veritas.research.manuscript.resources import Budget, Limits, ResourceLimit
    from veritas.research.manuscript.ring import Ring
    import pytest

    budget = Budget()
    ring = Ring(7, 19, 2, budget)
    assert ring.at_precision(7) is ring
    lower = ring.at_precision(3)
    assert lower == Ring(3, 19, 2, budget)
    assert lower.budget is budget
    for invalid in (7.0, True, 0):
        with pytest.raises(ValueError):
            ring.at_precision(invalid)
    for limits in (Limits(max_items=7), Limits(max_integer_bits=6)):
        budget.limits = limits
        with pytest.raises(ResourceLimit) as reused:
            ring.at_precision(7)
        with pytest.raises(ResourceLimit) as fresh:
            Ring(7, 19, 2, budget)
        assert str(reused.value) == str(fresh.value)
    assert budget.work == 0
    from veritas.research.manuscript import resources
    budget.limits = Limits(max_seconds=1)
    monkeypatch.setattr(resources, "monotonic", lambda: budget.started + 2)
    for p in (7, 3):
        with pytest.raises(ResourceLimit, match="elapsed-time allowance exhausted"):
            ring.at_precision(p)


def test_recovery_proof_extractor_tracks_values_and_control_flow():
    import runpy
    from pathlib import Path

    root = Path(__file__).resolve().parents[1]
    extractor = runpy.run_path(str(root / "scripts/extract_recovery_word.py"))
    source = extractor["SOURCE"].read_text()
    definitions = extractor["OUTPUT"].read_text()
    translate = extractor["translate"]
    assert translate(source) == definitions
    for original, changed in (
        ("scaled * (value & self.mask)", "scaled + (value & self.mask)"),
        ("other.multiplicity+k-1,k", "other.multiplicity+k+1,k"),
        ("current * x - tail_scale", "current * x + tail_scale"),
    ):
        assert translate(source.replace(original, changed)) != definitions
    for original, changed in (
        ("if loss > self.guard:", "if loss < self.guard:"),
        ("for k in range(q-i):", "for k in range(q-i-1):"),
        ("for j in range(1, count):", "for j in range(2, count):"),
    ):
        with pytest.raises(ValueError, match="control flow"):
            translate(source.replace(original, changed))


def test_rolling_weights_recover_each_monomial_on_an_asymmetric_grid():
    from veritas.research.manuscript.parameters import Node
    from veritas.research.manuscript.recovery import functional

    # Testing every monomial gives a square nonsingular confluent system for
    # these independent local coordinates (the nodes are distinct rationals).
    nodes = [Node(-3, 0, 5, 40), Node(-1, 0, 2, 40), Node(2, 1, 3, 40)]
    alpha = 8
    degree = sum(n.multiplicity for n in nodes) - 1
    rows = [functional(node, nodes, alpha, degree, budget()) for node in nodes]
    for k in range(degree + 1):
        value = sum(w * comb(k, j) * node.t**(k-j) * alpha**j
                    for node, row in zip(nodes, rows)
                    for j, w in enumerate(row) if j <= k)
        assert value == int(k == 0)
    for node, row in zip(nodes, rows):
        for count in range(node.multiplicity + 1):
            assert functional(node, nodes, alpha, count - 1, budget()) == row[:count]


@pytest.mark.parametrize('q,count', [(1, 1), (16, 1), (16, 7), (16, 16)])
def test_weight_loop_work_and_budget(q, count):
    from veritas.research.manuscript.parameters import Node
    from veritas.research.manuscript.recovery import functional
    from veritas.research.manuscript.resources import ResourceLimit

    node = Node(3, 0, q, 80)
    work = q + count - 1
    meter = Budget(Limits(max_work=work))
    weights = functional(node, [node], 8, count - 1, meter)
    assert weights == tuple(Fraction(-3, 8)**j for j in range(count))
    assert meter.work == work
    if work > 1:
        with pytest.raises(ResourceLimit):
            functional(node, [node], 8, count - 1, Budget(Limits(max_work=work - 1)))


def test_recovery_releases_previous_arrays_before_next_node(monkeypatch):
    import weakref
    from veritas.research.manuscript import recovery

    class Tracked(list):
        pass

    arrays = []
    original_weights = recovery.functional
    original_polynomial = recovery.interpolate_values

    def tracked_weights(*args, **kwargs):
        assert all(ref() is None for ref in arrays)
        result = Tracked(original_weights(*args, **kwargs))
        arrays.append(weakref.ref(result))
        return result

    def tracked_polynomial(*args, **kwargs):
        result = Tracked(original_polynomial(*args, **kwargs))
        arrays.append(weakref.ref(result))
        return result

    monkeypatch.setattr(recovery, 'functional', tracked_weights)
    monkeypatch.setattr(recovery, 'interpolate_values', tracked_polynomial)
    ring = Ring(7, 19, 2, budget())
    assert recover(1, 1, 1, ring, lambda node, x, working: working.integer(3)) == ring.integer(3)
    assert len(arrays) == 4
    assert all(ref() is None for ref in arrays)


def test_ring_rejects_precision_and_jet_length_before_allocation():
    from veritas.research.manuscript.resources import ResourceLimit

    meter = Budget(Limits(max_items=16, max_integer_bits=64))
    ring = Ring(4, 19, 1, meter)
    # Either value exceeds the platform index width. Allocating a mask or a
    # tuple first would raise OverflowError instead of a controlled refusal.
    oversized = 1 << 100
    with pytest.raises(ResourceLimit, match='coefficient exceeds integer bit allowance'):
        ring.at_precision(oversized)
    with pytest.raises(ResourceLimit, match='ring element exceeds allocation item allowance'):
        Ring(4, 19, oversized, meter)
