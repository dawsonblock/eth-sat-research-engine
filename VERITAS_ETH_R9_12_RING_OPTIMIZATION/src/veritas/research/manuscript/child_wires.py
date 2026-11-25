"""Dense child wire identifiers, ordered by side and parent wire occurrence."""


def child_wire_ids(wires, groups, owners, group):
    return {
        (side, edge): index
        for index, (side, edge) in enumerate(
            (side, edge)
            for side in ("row", "column")
            for edge in range(wires)
            if groups[side, owners[side, edge]] == group
        )
    }
