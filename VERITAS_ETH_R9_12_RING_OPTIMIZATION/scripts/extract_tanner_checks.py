"""Check the integer search, syndrome test and shortened row construction."""
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/hashes.py"

REVIEWED = """
def sparse_check_parameters(m, B, n):
    natural(m, 'clause count', 1)
    natural(B, 'clause density', 1)
    mu = m.bit_length()
    P = 20000 * B * B * mu * mu
    D0 = 320000 * B * B * mu * mu * mu
    return (mu, P, D0)

def _walsh_sum(shifts, b, d_G):
    total = 0
    for s in shifts:
        parity = (s & b).bit_count() & 1
        total += -1 if parity else 1
    return total

def _local_code(c_G, d_G, delta_num, delta_den, budget):
    threshold = -(-delta_num * d_G // delta_den) - 1
    if threshold <= 0:
        budget.items(c_G, 'local-code zero rows')
        return tuple((0 for _ in range(c_G)))
    budget.items(c_G, 'local-code row count')
    budget.items(d_G, 'local-code word positions')
    budget.bits(c_G * d_G + 1, 'local-code matrix index')
    for bits in range(1 << c_G * d_G):
        budget.tick(c_G * d_G)
        rows = [bits >> r * d_G & (1 << d_G) - 1 for r in range(c_G)]
        accepted = True
        for weight in range(1, threshold + 1):
            for positions in combinations(range(d_G), weight):
                budget.tick()
                word = 0
                for pos in positions:
                    word |= 1 << pos
                if not any(((row & word).bit_count() & 1 for row in rows)):
                    accepted = False
                    break
            if not accepted:
                break
        if accepted:
            return tuple(rows)
    raise ResourceLimit('local-code matrix enumeration exceeds allowance')

def sparse_checks(n, clauses, B, *, limits=Limits(), budget=None):
    budget = Budget(limits) if budget is None else budget
    m = len(clauses)
    if m == 0:
        return ()
    mu, P, D0 = sparse_check_parameters(m, B, n)
    d_G = min(m, D0)
    q_G = 1
    while q_G * d_G < m:
        q_G *= 2
    c_G = -(-d_G // (8 * B))
    delta_num, delta_den = (1, 100 * B * mu)
    rows_loc = _local_code(c_G, d_G, delta_num, delta_den, budget)
    if q_G == 1:
        budget.items(d_G, 'identity shifts')
        shifts = (0,) * d_G
    else:
        ell_G = q_G.bit_length() - 1
        eps_num, eps_den = (1, 200 * B * mu)
        shifts = _biased_shifts(d_G, ell_G, eps_num, eps_den, budget)
        if shifts is None:
            raise ResourceLimit('expander shift search exceeds allowance')
    budget.items(2 * q_G * c_G, 'initial parity-check rows')
    budget.bits(m, 'retained edge coordinates')
    A0 = []
    for u in range(q_G):
        for r in rows_loc:
            budget.tick(d_G)
            word = 0
            for j in range(d_G):
                e = u * d_G + j
                if e < m and r >> j & 1:
                    word |= 1 << e
            A0.append(word)
    for v in range(q_G):
        for r in rows_loc:
            budget.tick(d_G)
            word = 0
            for j in range(d_G):
                e = (v ^ shifts[j]) * d_G + j
                if e < m and r >> j & 1:
                    word |= 1 << e
            A0.append(word)
    return tuple(A0)

def _biased_shifts(d_G, ell_G, eps_num, eps_den, budget):
    budget.bits(ell_G + 1, 'nonzero b vector count')
    budget.bits(d_G * ell_G + 1, 'expander shift tuple')
    q_bound = 1 << ell_G
    budget.items(q_bound - 1, 'nonzero b vectors')
    nonzero_b = tuple(range(1, q_bound))
    mask = q_bound - 1
    for bits in range(1 << d_G * ell_G):
        budget.tick(d_G * ell_G)
        shifts = [bits >> j * ell_G & mask for j in range(d_G)]
        ok = True
        for b in nonzero_b:
            budget.tick(d_G)
            if abs(_walsh_sum(shifts, b, d_G)) * eps_den > eps_num * d_G:
                ok = False
                break
        if ok:
            return tuple(shifts)
    return None
"""

def verify(source):
    tree = ast.parse(source)
    for expected in ast.parse(REVIEWED).body:
        found = [f for f in tree.body if isinstance(f, ast.FunctionDef) and f.name == expected.name]
        if len(found) != 1:
            raise ValueError(f"missing or repeated {expected.name}")
        func = found[0]
        if ast.get_docstring(func):
            func.body.pop(0)
        if ast.dump(func) != ast.dump(expected):
            raise ValueError(f"{expected.name} differs from the reviewed sparse checks")


if __name__ == "__main__":
    verify(SOURCE.read_text())
    print("PASS_TANNER_CHECK_SOURCE")
