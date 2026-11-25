"""Source linear form for one directed packet tile."""


def source_moment(columns, bits, tile, width, exponent, precision):
    modulus = 1 << precision
    mask = modulus - 1
    value = 0
    for (slot, _), bit in zip(columns, bits):
        if slot % width == tile:
            offset = (slot - tile) // width
            value = (value + pow(offset, exponent, modulus) * bit) & mask
    return value
