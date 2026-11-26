"""Full node-specific Hermite reconstruction in the creation coefficient ring."""
from fractions import Fraction
from dataclasses import replace
from .parameters import hermite_nodes


def functional(node,nodes,alpha,degree,budget):
    """eq:tensor-hermite-origin, one node's reciprocal series at a time."""
    q=node.multiplicity;budget.items(q,'Hermite reciprocal series')
    inverse=[Fraction(1)]+[Fraction(0)]*(q-1);at_zero=Fraction(1)
    for other in nodes:
        if other.t==node.t:continue
        delta=node.t-other.t
        at_zero*=Fraction(-other.t,delta)**other.multiplicity
        ratio=Fraction(alpha,delta);factor=[Fraction(1)]
        for k in range(1,q):
            budget.tick();factor.append(-factor[-1]*ratio*Fraction(other.multiplicity+k-1,k))
        combined=[Fraction(0)]*q
        for i,left in enumerate(inverse):
            if left:
                for k in range(q-i):budget.tick();combined[i+k]+=left*factor[k]
        inverse=combined
    count = min(q, degree + 1)
    if count <= 0:
        return ()
    x = Fraction(-node.t, alpha)
    value = Fraction(0)
    for coefficient in reversed(inverse):
        budget.tick()
        value = value * x + coefficient
    current = at_zero * value
    weights = [current]
    if count > 1:
        tail_scale = at_zero * x**q
        for j in range(1, count):
            budget.tick()
            # Multiplication by x advances all powers. Drop the old last
            # coefficient, whose new power is always q.
            current = current * x - tail_scale * inverse[q-j]
            weights.append(current)
    return tuple(weights)


def full_jet_loss(M, a, u, i):
    """Maximum denominator valuation over the complete scaled jet at level i."""
    if not 0 <= i < u <= min(a, M):
        raise ValueError("inadmissible tapered node")
    n = a - i
    k = u - i
    h = (3*M + u - 1) // u
    outer_loss = h * (6 * 2**n - (2*k + 6) * 2**(n-k) - k*(n+2))
    return outer_loss + (h*k - 1)*(n+1)


class ScaledAccumulator:
    """Store 2**guard times each jet sum modulo 2**(precision+guard)."""

    def __init__(self, ring, guard):
        width = ring.p + guard
        ring.budget.bits(width, 'scaled Hermite coordinate')
        self.guard = guard
        self.modulus = 1 << width
        self.mask = self.modulus - 1
        self.totals = [[0] * ring.e for _ in range(ring.ell)]

    def add(self, weight, coefficient, budget):
        denom = weight.denominator
        loss = (denom & -denom).bit_length() - 1
        if loss > self.guard:
            raise ArithmeticError('Hermite weight exceeds accumulator precision')
        odd = (denom >> loss) & self.mask
        unit = pow(odd, -1, self.modulus)
        scaled = ((weight.numerator & self.mask) * unit) & self.mask
        scaled = (scaled << (self.guard - loss)) & self.mask
        for row, values in zip(self.totals, coefficient):
            for k, value in enumerate(values):
                budget.tick()
                row[k] = (row[k] + scaled * (value & self.mask)) & self.mask

    def result(self):
        low_bits = (1 << self.guard) - 1
        if any(value & low_bits for row in self.totals for value in row):
            raise ArithmeticError('nonintegral reconstructed contraction')
        return tuple(tuple(value >> self.guard for value in row) for row in self.totals)


def evaluate_scalar(polynomial,x,ring):
    out=ring.zero_scalar
    for c in reversed(polynomial):out=ring.scalar_add(ring.scalar_mul(out,x),c)
    return out


def interpolate_values(degree,ring,evaluate):
    """Online Newton interpolation at all d+1 binary-coordinate lifts."""
    if degree+1>1 << ring.e:raise ValueError('insufficient residue-field interpolation capacity')
    ring.budget.items((degree+2)*ring.e*(ring.ell+1),'interpolation state')
    polynomial=[];basis=[ring.one_scalar]
    for index in range(degree+1):
        ring.budget.tick();x=tuple((index >> j)&1 for j in range(ring.e))
        value=ring.canonical(evaluate(x))
        old=ring.zero
        for c in reversed(polynomial):old=ring.add(ring.scale(old,x),c)
        denominator=evaluate_scalar(basis,x,ring)
        coefficient=ring.scale(ring.sub(value,old),ring.inverse(denominator))
        polynomial.append(ring.zero)
        polynomial=[ring.add(c,ring.scale(coefficient,b)) for c,b in zip(polynomial,basis)]
        next_basis=[ring.zero_scalar]*(len(basis)+1)
        for j,b in enumerate(basis):
            next_basis[j]=ring.scalar_sub(next_basis[j],ring.scalar_mul(x,b))
            next_basis[j+1]=ring.scalar_add(next_basis[j+1],b)
        basis=next_basis
    return tuple(polynomial)


def recover(M,a,u,target_ring,evaluate_point,*,experimental_precision=False):
    """Obtain every required local polynomial and reconstruct F(0).

    evaluate_point receives (node, binary lift, node Ring). All derivative and
    V coefficients retain the node's own prescribed p_t; no common-precision
    or constant-degree experimental schedule is substituted.
    """
    budget=target_ring.budget;L=1 << a;degree=M*(2*L-1)
    budget.items(2*L,'Hermite node inventory')
    nodes=tuple(hermite_nodes(M,a,u,target_ring.p))
    if sum(n.multiplicity for n in nodes)<=degree:raise ArithmeticError('insufficient Hermite multiplicity')
    if experimental_precision:
        # The full jet fits the interpolation degree: for a=1, u=1 and
        # q_t<=3M. For a>=2, q_t<=4M and the degree is at least 7M.
        # The last scaled-jet weight attains the guard exactly.
        nodes = tuple(replace(node, precision=target_ring.p +
                              full_jet_loss(M, a, u, node.valuation)) for node in nodes)
    guard_by_level = {i: full_jet_loss(M, a, u, i) for i in range(u)}
    accumulator = ScaledAccumulator(target_ring, max(guard_by_level.values()))
    for node in nodes:
        weights=functional(node,nodes,2*L,degree,budget)
        guard = guard_by_level[node.valuation]
        if len(weights) == node.multiplicity:
            denominator = weights[-1].denominator
            if (denominator & -denominator).bit_length() - 1 != guard:
                raise ArithmeticError('last scaled jet does not attain the exact loss')
        for weight in weights:
            loss=(weight.denominator&-weight.denominator).bit_length()-1
            if loss > guard:raise ArithmeticError('scaled jet exceeds the exact loss')
            if node.precision<target_ring.p+loss:raise ArithmeticError('tapered precision is insufficient')
        ring=target_ring.at_precision(node.precision)
        polynomial=interpolate_values(degree,ring,lambda z:evaluate_point(node,z,ring))
        for coefficient,weight in zip(polynomial,weights):
            accumulator.add(weight, coefficient, budget)
        # The next Newton interpolation can descend recursively. Release this
        # node's polynomial and weights before that suspension.
        del polynomial, weights, coefficient, weight
    return accumulator.result()
