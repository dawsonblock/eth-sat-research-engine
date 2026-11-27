"""eq:tensor-cauchy evaluated after exact cancellation of powers of two."""
from dataclasses import dataclass
from math import factorial


@dataclass(frozen=True)
class Point:
    L: int
    t: int
    zeta: tuple[int, ...]
    precision: int
    f: int
    ell: int

    def __post_init__(self):
        if type(self.L) is not int or self.L<2 or self.L&(self.L-1):raise ValueError('power-of-two packet width required')
        if type(self.t) is not int or not -self.L<=self.t<self.L or not self.t:raise ValueError('nonzero Cauchy node required')
        if len(self.zeta)!=self.f.bit_length()-1 or any(type(c) is not int or not 0<=c<(1 << self.precision) for c in self.zeta):
            raise ValueError('canonical interpolation coordinates required')

    @property
    def coordinate(self):return (abs(self.t)&-abs(self.t)).bit_length()-1


def _crossing_inverse(ring, unit):
    """Invert a crossing denominator congruent to one modulo two."""
    out = ring.one_scalar
    two = ring.scalar(2)
    for _ in range((ring.p - 1).bit_length()):
        out = ring.scalar_mul(out, ring.scalar_sub(two, ring.scalar_mul(unit, out)))
    if ring.scalar_mul(unit, out) != ring.one_scalar:
        raise ArithmeticError('crossing denominator inverse failed')
    return out


class Kernel:
    def __init__(self,point,ring):
        if (point.precision,point.f,point.ell)!=(ring.p,ring.f,ring.ell):raise ValueError('point ring mismatch')
        self.point,self.ring=point,ring
        L=point.L
        ring.budget.bits(2*L*L.bit_length(),'Cauchy denominator')
        derivative=(-1 if (L-1)&1 else 1)*factorial(L)*factorial(L-1)
        self.denominator_twos=(abs(derivative)&-abs(derivative)).bit_length()-1
        self.odd_inverse=pow(derivative//(1 << self.denominator_twos),-1,1 << ring.p)
        ring.budget.tick(2*L)

    def _normalized_factor(self, difference, valuation):
        """The odd part of the shifted factor after exact integer division."""
        ring = self.ring
        scale = (2 * self.point.L) >> valuation
        return ring.scalar_add(
            ring.scalar(difference // (1 << valuation)),
            ring.scalar_mul(ring.scalar(scale), self.point.zeta),
        )

    def value(self, x, y):
        point, ring = self.point, self.ring
        if not 0 <= x < point.L or not 0 <= y < point.L:
            raise ValueError('invalid packet slot')
        skipped = y - x
        difference = point.t - skipped
        # Normalized.removed_exponent: every grid derivative has the same
        # 2-adic valuation. Replacing the skipped factor gives this exact loss.
        remaining = 0
        if difference:
            valuation = (abs(difference) & -abs(difference)).bit_length() - 1
            remaining = point.L.bit_length() - valuation
        out = ring.one_scalar
        for root in range(-point.L, point.L):
            if root == skipped:
                continue
            difference = point.t - root
            if difference:
                valuation = (abs(difference) & -abs(difference)).bit_length() - 1
                factor = self._normalized_factor(difference, valuation)
            else:
                factor = point.zeta
            out = ring.scalar_mul(out, factor)
        return ring.scalar_mul(out, ring.scalar(self.odd_inverse * pow(2, remaining, 1 << ring.p)))

    def mode_coefficient(self,x,y0,b):
        q,r=self.point,self.ring;i=q.coordinate;d=q.t-y0+x
        if not d:raise ValueError('zero crossing denominator')
        v=(abs(d)&-abs(d)).bit_length()-1
        if v>i:raise ValueError('row does not cross the specified tile')
        unit=self._normalized_factor(d, v)
        ratio=r.scalar_mul(r.scalar(1 << (i+1-v)),_crossing_inverse(r, unit))
        value=r.scalar_mul(self.value(x,y0),r.scalar_pow(ratio,b))
        crossing_weight = q.L.bit_length() - i + b
        if r.valuation(value)<min(r.p,crossing_weight):raise ArithmeticError('mode valuation bound failed')
        return value
