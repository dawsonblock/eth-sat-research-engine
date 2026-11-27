"""Source linear form for one directed packet tile."""


def _masked_power(base, exponent, mask):
    if exponent < 0:
        return pow(base, exponent, mask + 1)
    base &= mask
    out = 1 & mask
    while exponent:
        if exponent & 1:
            out = (out * base) & mask
        exponent >>= 1
        if exponent:
            base = (base * base) & mask
    return out


def source_moment(columns, bits, tile, width, exponent, precision):
    mask = (1 << precision) - 1
    value = 0
    for (slot, _), bit in zip(columns, bits):
        if slot % width == tile:
            offset = (slot - tile) // width
            value = (value + _masked_power(offset, exponent, mask) * bit) & mask
    return value
