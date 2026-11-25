"""Natural-number kernels used by the manuscript traversal.

The release gate translates these single expressions into Lean. All callers
supply natural operands and a positive divisor for the jet height.
"""


def level_width(lam, depth):
    return (lam >> 17) >> depth


def jet_height(wires, width):
    return (3 * wires + max(0, width - 1)) // width


def jet_order(height, width, valuation):
    return height * max(0, width - valuation)


def jet_precision(parent, height, length, valuation, wires, exponent):
    return parent + 8 * height * (length >> valuation) + 8 * wires * (exponent + 1)
