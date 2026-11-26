"""Check that the actual equality components implement the normalized clauses."""
from .model import ClauseTensor, EqualityTensor


def check_components(formula, encoded, budget):
    """Compute equality closure without relying on encoder-internal variable labels.

    The input formula is already normalized. Each clause port names its variable
    in formula order. Every closure class must have exactly one such variable
    and all occurrences of each variable must lie in the same class.
    """
    network = encoded.network
    budget.items(network.wires, 'CNF component index')
    budget.tick(network.wires)
    parent = list(range(network.wires))
    size = [1] * network.wires

    def root(wire):
        while parent[wire] != wire:
            budget.tick()
            parent[wire] = parent[parent[wire]]
            wire = parent[wire]
        return wire

    clause_rows = {}
    for vertex in network.vertices:
        budget.tick(len(vertex.ports) + 1)
        tensor = vertex.tensor
        if tensor.creation_precision != encoded.precision:
            raise ArithmeticError('CNF vertex precision differs from encoding')
        if type(tensor) is ClauseTensor:
            if vertex.side != 'row' or vertex.identity >= len(formula.clauses):
                raise ArithmeticError('unexpected CNF clause row')
            clause_rows[vertex.identity] = vertex
            continue
        if type(tensor) is not EqualityTensor:
            raise ArithmeticError('unexpected CNF tensor')
        if vertex.side == 'column' and len(vertex.ports) != 2:
            raise ArithmeticError('subdivision must have two ports')
        if vertex.side == 'row' and not 1 <= len(vertex.ports) <= 3:
            raise ArithmeticError('invalid variable equality arity')
        head = root(vertex.ports[0])
        for wire in vertex.ports[1:]:
            other = root(wire)
            if head != other:
                if size[head] < size[other]:
                    head, other = other, head
                parent[other] = head
                size[head] += size[other]

    if len(clause_rows) != len(formula.clauses):
        raise ArithmeticError('missing CNF clause row')
    component_variable = {}
    variable_component = {}
    for index, clause in enumerate(formula.clauses):
        row = clause_rows[index]
        if row.tensor.positive != tuple(literal > 0 for literal in clause):
            raise ArithmeticError('CNF clause polarity or arity mismatch')
        for wire, literal in zip(row.ports, clause, strict=True):
            budget.tick()
            variable = abs(literal)
            group = root(wire)
            if (component_variable.setdefault(group, variable) != variable or
                    variable_component.setdefault(variable, group) != group):
                raise ArithmeticError('CNF equality components disagree with declared variables')

    for wire, representative in enumerate(parent):
        if representative == wire and wire not in component_variable:
            raise ArithmeticError('unattached CNF equality component')
    used = len(variable_component)
    if encoded.unused != formula.n - used:
        raise ArithmeticError('unused-variable count disagrees with equality components')
    return used
