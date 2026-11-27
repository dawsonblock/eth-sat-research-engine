"""One proposed finite split, checked without tensor entries or recursive calls."""

from collections import Counter
from dataclasses import dataclass, replace

from .certified_modes import validate_packet_inventory
from .parameters import Schedule, natural
from .recovery import full_jet_loss
from .resources import Budget, Limits, ResourceLimit


@dataclass(frozen=True)
class SplitPolicy:
    max_child_calls: int
    shrink_divisor: int = 1
    search_root_shifts: bool = False

    def __post_init__(self):
        natural(self.max_child_calls, 'child-call ceiling', 0)
        natural(self.shrink_divisor, 'shrink divisor', 1)
        if type(self.search_root_shifts) is not bool:
            raise TypeError('search_root_shifts must be Boolean')


class SplitRejected(Exception):
    def __init__(self, report):
        self.report = report
        super().__init__(', '.join(report['reasons']))


def check_inventory_size(a, radix, budget):
    # Even a single occupied label needs a padded height of at least L.
    budget.bits(2*a*radix.bit_length() + 1, 'candidate inventory size')
    budget.items(radix**(2*a), 'minimum padded packet inventory')


def _tuple_factors(layout, i, precision, certified, budget):
    """Each (channels, degree) contributes binom(channels + degree, degree)."""
    tile_count = 1 << (i+1)
    weight_room = precision - 1
    factors = Counter()
    active = 0
    for packet in layout.packets:
        budget.tick()
        low, high = packet.pattern[i]
        if low == high:
            continue
        active += 1
        if not certified:
            continue
        # Row bits at coordinate i select one target. A source column
        # supplies its residue tile, and allows b>0 only for nonzero quotient.
        rows = [0, 0]
        tile_channels = {}
        for slot, _ in packet.slots:
            budget.tick()
            tile = slot % tile_count
            rows[tile >> i] += 1
            if slot >= tile_count:
                tile_channels[tile] = weight_room
            else:
                tile_channels.setdefault(tile, min(1, weight_room))
        channels = [0, 0]
        for tile, count in tile_channels.items():
            channels[tile >> i] += count
        for count, capacity in zip(channels, rows):
            if count and capacity:
                factors[count, min(capacity, weight_room)] += 1
    if not certified and active and weight_room:
        # Dropping weights to one gives an upper bound on all legal histograms.
        factors[active*tile_count*weight_room, weight_room] = 1
    return factors


def _bounded_product(factors, ceiling, budget):
    """Compute the stars-and-bars product until exceeding the comparison ceiling."""
    value = 1
    for (channels, degree), copies in factors.items():
        n = channels + degree
        coefficient = 1
        for j in range(1, min(channels, degree)+1):
            budget.tick()
            budget.bits(coefficient.bit_length() + n.bit_length(), 'binomial product')
            coefficient = coefficient * (n-j+1) // j
            if coefficient > ceiling:
                return None
        for _ in range(copies):
            budget.tick()
            if value > ceiling // coefficient:
                return None
            value *= coefficient
    return value


def inspect_split(network, layout, experiment, precision, extension_degree, policy, remaining, budget):
    """Price immediate requests at every Hermite node of this one parent."""
    if (layout.a, layout.r) != (experiment.a, experiment.radix) or not 1 <= experiment.u <= network.wires:
        raise ValueError('candidate geometry does not match the split')
    if not 0 <= remaining <= policy.max_child_calls:
        raise ValueError('invalid remaining child-call allowance')
    validate_packet_inventory(network, layout, budget)
    wires = network.wires
    wire_limit = min(wires-1, wires // policy.shrink_divisor)
    points_per_node = wires * (2*layout.L-1) + 1
    field_fits = (points_per_node-1).bit_length() <= extension_degree
    levels = []
    total = 0
    # Small upper bounds remain directly readable, including on refusals.
    # Larger ones are still reported exactly as a sum of factored bounds.
    comparison = max(remaining, (1 << 128)-1)
    reasons = []
    if not field_fits:
        reasons.append('interpolation grid exceeds field capacity')
    for i in range(experiment.u):
        budget.items(layout.r, 'child wire counts')
        loads = [0] * layout.r
        for vertex in network.vertices:
            budget.tick()
            group = layout.labels(vertex.side)[vertex.identity][i]
            loads[group] += len(vertex.ports)
        if sum(loads) != 2*wires:
            raise ArithmeticError('child endpoint count mismatch')
        if max(loads) > wire_limit and 'child wire ceiling exceeded' not in reasons:
            reasons.append('child wire ceiling exceeded')
        node_precision = precision + full_jet_loss(wires, layout.a, experiment.u, i)
        factors = _tuple_factors(layout, i, node_precision, experiment.certified_support, budget)
        node_count = layout.L >> i  # signed nonzero nodes of valuation i
        multiplier = node_count * points_per_node * layout.r
        tuples = _bounded_product(factors, comparison, budget)
        if total is not None:
            if tuples is None or tuples > (comparison-total) // multiplier:
                total = None
            else:
                total += multiplier * tuples
        levels.append(dict(valuation=i, node_precision=node_precision, nodes=node_count,
                           points_per_node=points_per_node, child_wires=loads,
                           request_multiplier=multiplier, tuples_per_point_upper_bound=tuples,
                           binomial_factors=[dict(channels=c, degree=d, copies=m)
                                             for (c, d), m in sorted(factors.items())]))
    if total is None or total > remaining:
        reasons.append('child-call upper bound exceeds remaining allowance')
    return dict(status='SPLIT_REJECTED' if reasons else 'SPLIT_ADMITTED', reasons=reasons,
                parent_wires=wires, parent_precision=precision, child_wire_ceiling=wire_limit,
                remaining_child_calls=remaining, immediate_child_calls_upper_bound=total,
                padded_packets=len(layout.packets), levels=levels,
                schedule=experiment.description(), scope='IMMEDIATE_CHILD_REQUESTS',
                source_qualified=False, complexity_proven=False)


def plan_split(network, experiment, precision, extension_degree, policy, remaining, budget, *, root):
    """Build the packing once. Rotations preserve loads of ordered label classes."""
    check_inventory_size(experiment.a, experiment.radix, budget)
    base = replace(experiment, column_shift=0).layout(network, budget)
    shifts = range(base.r) if root and policy.search_root_shifts else (experiment.column_shift,)
    best = None
    best_key = None
    tried = []
    for shift in shifts:
        candidate = replace(experiment, column_shift=shift)
        budget.tick(len(base.columns)*base.a + network.wires + len(base.packets))
        layout = candidate.shift_columns(network, base, budget)
        report = inspect_split(network, layout, candidate, precision, extension_degree, policy, remaining, budget)
        calls = report['immediate_child_calls_upper_bound']
        largest = max(max(level['child_wires']) for level in report['levels'])
        key = (report['status'] != 'SPLIT_ADMITTED', calls is None, calls or 0, largest, shift)
        if best_key is None or key < best_key:
            best_key = key
            best = candidate, layout, report
        tried.append(dict(column_shift=shift, status=report['status'], upper_bound=calls, largest_child=largest))
    best[2]['candidates'] = tried
    return best


def preflight_scaled(network, *, precision, experiment, policy, ell=1, limits=Limits(), budget=None):
    """Check the first scaled split. No tensor callback, point or child is evaluated."""
    from .experimental import ScaledExperiment
    from .model import Network
    if type(network) is not Network or type(experiment) is not ScaledExperiment or type(policy) is not SplitPolicy:
        raise TypeError('expected a Network, ScaledExperiment and SplitPolicy')
    natural(precision, 'parent precision', 1)
    natural(ell, 'jet length', 1)
    if any(v.tensor.creation_precision != precision for v in network.vertices):
        raise ValueError('root creation precision mismatch')
    budget = Budget(limits) if budget is None else budget
    try:
        if not network.wires:
            return dict(status='DIRECT_LEAF', parent_wires=0, immediate_child_calls_upper_bound=0)
        if experiment.u > network.wires:
            return dict(status='SPLIT_REJECTED', reasons=['u exceeds parent wire count'])
        s = max(2, network.wires, precision, ell, network.maximum_degree**2)
        _, _, result = plan_split(network, experiment, precision, Schedule(s).extension_degree,
                                  policy, policy.max_child_calls, budget, root=True)
        return dict(result, ledger=budget.report())
    except ResourceLimit as exc:
        return dict(status='INCONCLUSIVE_RESOURCE_LIMIT', reason=str(exc), ledger=budget.report())
