from dataclasses import replace
from math import comb, prod
import json

import pytest

from veritas.research.manuscript import cli
from veritas.research.manuscript.cauchy import Point
from veritas.research.manuscript.certified_modes import SupportCertificateError
from veritas.research.manuscript.children import child
from veritas.research.manuscript.cnf import Formula, encode
from veritas.research.manuscript.experimental import ScaledExperiment, count_scaled_cnf
from veritas.research.manuscript.layout_preflight import (
    SplitPolicy, _tuple_factors, inspect_split, preflight_scaled,
)
from veritas.research.manuscript.model import EqualityTensor, Network, Vertex
from veritas.research.manuscript.parameters import hermite_nodes
from veritas.research.manuscript.recovery import full_jet_loss
from veritas.research.manuscript.resources import Budget, Limits


FORMULA = Formula(2, ((1, 2),))
EXPERIMENT = ScaledExperiment(radix=4, column_shift=2, certified_support=True)
LIMITS = Limits(max_work=100_000_000)


def proposed(experiment=EXPERIMENT, ceiling=1664, divisor=2, **kwargs):
    encoded = encode(FORMULA, Budget())
    return preflight_scaled(encoded.network, precision=encoded.precision, experiment=experiment,
                            policy=SplitPolicy(ceiling, divisor), **kwargs)


def test_gate_accepts_exact_boundary_and_real_execution_matches():
    report = proposed()
    assert report['status'] == 'SPLIT_ADMITTED'
    level, = report['levels']
    assert level['child_wires'] == [2, 2, 2, 2]
    assert report['ledger']['calls'] == report['ledger']['interpolation_points'] == 0
    assert report['immediate_child_calls_upper_bound'] == 1664
    run = count_scaled_cnf(FORMULA, experiment=EXPERIMENT, limits=LIMITS,
                           split_policy=SplitPolicy(1664, 2))
    assert run['count'] == 3
    assert run['ledger']['calls'] - 1 == report['immediate_child_calls_upper_bound']
    assert run['ledger']['interpolation_points'] == level['nodes'] * level['points_per_node']


@pytest.mark.parametrize(('experiment','ceiling','divisor','reason'), [
    (EXPERIMENT, 1663, 2, 'child-call upper bound'),
    (EXPERIMENT, 2000, 8, 'child wire ceiling'),
    (replace(EXPERIMENT, column_shift=1), 2000, 1, 'child wire ceiling'),
])
def test_refusal_before_first_point(experiment, ceiling, divisor, reason):
    result = count_scaled_cnf(FORMULA, experiment=experiment, split_policy=SplitPolicy(ceiling, divisor))
    assert result['status'] == 'INCONCLUSIVE_LAYOUT_PREFLIGHT' and 'count' not in result
    assert reason in result['reason']
    assert result['ledger']['calls'] == 1 and result['ledger']['interpolation_points'] == 0


def test_descendants_share_the_same_allowance():
    result = count_scaled_cnf(FORMULA, experiment=replace(EXPERIMENT, active_depth=2),
                              split_policy=SplitPolicy(1664), limits=LIMITS)
    assert result['status'] == 'INCONCLUSIVE_LAYOUT_PREFLIGHT' and 'count' not in result
    assert result['preflight']['remaining_child_calls'] == 0
    assert result['preflight']['depth'] == 1
    assert 'child-call upper bound' in result['reason']


def test_auto_rotation_used_by_the_numerical_executor():
    policy = SplitPolicy(1664, 2, search_root_shifts=True)
    encoded = encode(FORMULA, Budget())
    start = replace(EXPERIMENT, column_shift=0)
    plan = preflight_scaled(encoded.network, precision=encoded.precision, experiment=start, policy=policy)
    assert [c['column_shift'] for c in plan['candidates'] if c['status']=='SPLIT_ADMITTED'] == [2]
    result = count_scaled_cnf(FORMULA, experiment=start, split_policy=policy, limits=LIMITS)
    assert result['count'] == 3
    assert result['experimental_scaling']['column_label_shift'] == 2
    assert result['ledger']['calls'] - 1 == plan['immediate_child_calls_upper_bound']


def multigraph():
    # Parallel wire occurrences share endpoints. Isolated tensors add no wires.
    return Network(4, tuple(Vertex(side, j, ports, EqualityTensor(len(ports), 2))
                            for side in ('row', 'column')
                            for j, ports in enumerate(((0, 1, 2), (3,), ()))))


@pytest.mark.parametrize('certified', [True, False])
def test_all_levels_against_constructed_children_and_mode_odometer(certified):
    network = multigraph()
    exp = ScaledExperiment(a=2, u=2, radix=3, column_shift=1, certified_support=certified)
    policy = SplitPolicy(10**6)
    budget = Budget(LIMITS)
    layout = exp.layout(network, budget)
    report = inspect_split(network, layout, exp, 2, 8, policy, policy.max_child_calls, budget)
    nodes = tuple(hermite_nodes(network.wires, exp.a, exp.u, 2))
    for level in report['levels']:
        i = level['valuation']
        assert level['nodes'] == sum(n.valuation == i for n in nodes)
        assert level['node_precision'] == 2 + full_jet_loss(network.wires, exp.a, exp.u, i)
        for precision in (1, 2, 3):
            point = Point(layout.L, 1 << i, (0, 0, 0, 0), precision, 19, 1)
            domain = exp.domain(network, layout, point, budget)
            factors = _tuple_factors(layout, i, precision, certified, budget)
            bound = prod(comb(n+d, d)**copies for (n, d), copies in factors.items())
            assert sum(1 for _ in domain.tuples()) <= bound
            zero = (0,)*domain.size
            wires = [child(network, layout, domain, zero, g, require_bounds=False).wires
                     for g in range(layout.r)]
            assert wires == level['child_wires']
            assert sum(wires) == 2*network.wires


def test_represent_huge_bound_and_reject_corrupted_layout():
    network = multigraph()
    exp = ScaledExperiment(radix=4)
    budget = Budget()
    layout = exp.layout(network, budget)
    policy = SplitPolicy(100)
    report = inspect_split(network, layout, exp, 100000, 8, policy, 100, budget)
    assert report['status'] == 'SPLIT_REJECTED'
    assert report['immediate_child_calls_upper_bound'] is None
    assert report['levels'][0]['binomial_factors']
    with pytest.raises(SupportCertificateError):
        inspect_split(network, replace(layout, packets=layout.packets[:-1]), exp, 2, 8, policy, 100, budget)


def test_field_and_planning_limits():
    network = multigraph()
    budget = Budget()
    exp = ScaledExperiment(radix=4)
    layout = exp.layout(network, budget)
    report = inspect_split(network, layout, exp, 2, 2, SplitPolicy(1000), 1000, budget)
    assert 'interpolation grid exceeds field capacity' in report['reasons']
    for limits in (Limits(max_items=4), Limits(max_work=1)):
        assert proposed(limits=limits)['status'] == 'INCONCLUSIVE_RESOURCE_LIMIT'
    assert proposed(experiment=replace(EXPERIMENT, a=5, u=5))['status'] == 'SPLIT_REJECTED'


def test_manuscript_entry_excludes_the_adaptive_policy():
    from veritas.research.manuscript.executor import _contract
    with pytest.raises(ValueError, match='explicit finite experiment'):
        _contract(multigraph(), s=4, precision=2, split_policy=SplitPolicy(1000))


def test_cli_dimacs_preflight_and_trivial_formula(tmp_path, capsys):
    inp = tmp_path/'input.cnf'
    args = ['preflight-scaled','--dimacs',str(inp),'--a','1','--u','1','--radix','4',
            '--column-shift','2','--active-depth','1','--mode-policy','certified',
            '--max-child-calls','1664','--shrink-divisor','2']
    inp.write_text('p cnf 2 1\n1 2 0\n')
    cli.main(args)
    assert json.loads(capsys.readouterr().out)['status'] == 'SPLIT_ADMITTED'
    inp.write_text('p cnf 2 1\n1 -1 0\n')
    cli.main(args)
    assert json.loads(capsys.readouterr().out)['immediate_child_calls_upper_bound'] == 0
