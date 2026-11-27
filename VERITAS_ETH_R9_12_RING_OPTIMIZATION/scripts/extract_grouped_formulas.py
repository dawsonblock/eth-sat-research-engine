"""Extract sparse-branch arithmetic and check the source paths supplying its inputs."""
import argparse
import ast
from pathlib import Path

from extract_preflight import expression, match

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/sparse_query.py"
OUTPUT = ROOT / "proofs_mathlib/ModeCount/GroupedExpressions.lean"


def translate(source):
    functions = {node.name: node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)}
    captures = {}

    def check(code, nodes):
        match(ast.parse(code).body, nodes, captures)

    enum = functions["_enumerate_arrays"]
    check("a = len(system)\nK = __cap", enum.body[1:3])
    check("bounds = [[_incidences(system, test_groups[g], set(variable_groups[h])) "
          "for h in range(len(variable_groups))] for g in range(len(test_groups))]\n"
          "limits = tuple(tuple(len(pair) for pair in row) for row in bounds)\n"
          "counters = [0] * (len(test_groups) * len(variable_groups))\nJ2 = len(counters)",
          enum.body[3:-1])
    loop = enum.body[-1]
    if not isinstance(loop, ast.While) or ast.literal_eval(loop.test) is not True or loop.orelse:
        raise ValueError("unsupported degree array traversal")
    check("budget.tick(J2 + 1)", loop.body[:1])
    check("index = 0\nfor j, bit in enumerate(bits):\n    index |= bit << j\n"
          "count = comb_cached(len(incidences), d)\n"
          "if index >= count:\n    return None\n"
          "if count == 1:\n    return set(incidences) if d else set()\n"
          "return {incidences[j] for j in subset_unrank(len(incidences), d, index)}",
          functions["_decode_block"].body[1:])
    check("if __accept:\n    yield tuple(d)", [loop.body[5]])
    check("pos = J2 - 1\n"
          "while pos >= 0:\n"
          "    g, h = divmod(pos, len(variable_groups))\n"
          "    if counters[pos] < limits[g][h]:\n"
          "        counters[pos] += 1\n"
          "        overflow = False\n"
          "        break\n"
          "    counters[pos] = 0\n"
          "    pos -= 1\n"
          "if overflow:\n    return", loop.body[6:])
    check("total = 0\nd = []\noverflow = True\n"
          "for g in range(len(test_groups)):\n"
          "    row = []\n"
          "    for h in range(len(variable_groups)):\n"
          "        row.append(counters[g * len(variable_groups) + h])\n"
          "        total += row[-1]\n"
          "    d.append(tuple(row))", loop.body[1:5])
    check("p = ell = __precision", [next(n for n in ast.walk(functions["common_zeros"])
          if isinstance(n, ast.Assign) and len(n.targets) == 2)])
    admission = functions["_degree_admission"]
    check("K = __admission", [admission.body[1]])
    # The proof of eventual admission models the integer DP and the source's
    # heavy-variable threshold. Keep their executable control flow in scope.
    check("""return tuple(sorted((i, v) for i in test_group
        for v in (set().union(*system[i]) if system[i] else set()) if v in variable_set))""",
          functions["_incidences"].body[1:])
    check("""budget.items(len(test_groups) * len(variable_groups), 'incidence size grid')
sizes = []
for tests in test_groups:
    row = []
    for variables in variable_groups:
        N = len(_incidences(system, tests, set(variables)))
        budget.tick(N + 1)
        row.append(N)
    sizes.append(row)
limit = Schedule(s).delta
checked = 0
witness = None
for side, groups in (('row', sizes), ('column', tuple(zip(*sizes)))):
    for index, incidences in enumerate(groups):
        degree = _maximum_indexed_degree(incidences, K, budget)
        if degree > checked:
            checked = degree
            witness = (side, index)
if checked > limit:
    return dict(admitted=False, degree=checked, limit=limit, side=witness[0],
                group=witness[1], degree_cap=K)
return dict(admitted=True, degree=checked, limit=limit)""", admission.body[2:])
    maximum = functions["_maximum_indexed_degree"]
    check("""capacity = min(K, sum(N // 2 for N in incidence_sizes))
budget.items(3 * (capacity + 1), 'degree-admission dynamic program')
budget.tick(len(incidence_sizes) + 1)
dp = [0] * (capacity + 1)
for N in incidence_sizes:
    last = min(N // 2, capacity)
    if not last:
        continue
    widths = [0]
    coefficient = 1
    for d in range(1, last + 1):
        budget.tick()
        budget.bits(coefficient.bit_length() + N.bit_length(), 'degree-admission binomial intermediate')
        coefficient = coefficient * (N - d + 1) // d
        widths.append((coefficient - 1).bit_length())
    following = [0] * (capacity + 1)
    for available in range(capacity + 1):
        best = 0
        for d in range(min(last, available) + 1):
            budget.tick()
            best = max(best, dp[available - d] + widths[d])
        following[available] = best
    dp = following
return dp[-1]""", maximum.body[4:])
    section = functions["common_zeros"].body[-1].body
    start = next(i for i, node in enumerate(section) if isinstance(node, ast.Assign)
                 and isinstance(node.targets[0], ast.Name) and node.targets[0].id == "lam")
    check("""lam = max(1, (n - 1).bit_length())
nu = max(1, (lam - 1).bit_length())
s = n * nu
scope_sizes = scopes(system)
N0 = sum(len(I) for I in scope_sizes)
root = isqrt(lam)
D_star = max(1, -(-N0 // n)) * (root if root * root == lam else root + 1)
heavy = sorted(v for v in range(n) if sum(1 for I in scope_sizes if v in I) > D_star)""",
          section[start:start + 8])
    bound = expression(captures["__cap"], {"k_bound": "k", "a": "a", "ell": "ell"})
    other = expression(captures["__admission"], {"k_bound": "k", "len(system)": "a", "ell": "ell"})
    if bound != other:
        raise ValueError("enumeration and admission use different caps")
    accept = expression(captures["__accept"], {"total": "total", "K": "K"})
    precision = expression(captures["__precision"], {"n": "n"})
    network = functions["build_network"]
    check("test_groups = _blocks(range(len(system)), J)\n"
          "variable_groups = _blocks(free, J)\n"
          "incidence = [[_incidences(system, test_groups[g], set(variable_groups[h])) "
          "for h in range(J)] for g in range(J)]\n"
          "widths = [[wire_bits(comb_cached(len(incidence[g][h]), degree_array[g][h])) "
          "for h in range(J)] for g in range(J)]\n"
          "ports = {}\nwire = 0\nfor g in range(J):\n    for h in range(J):\n"
          "        ports['row',g,h] = tuple(range(wire, wire + widths[g][h]))\n"
          "        ports['column',h,g] = ports['row',g,h]\n        wire += widths[g][h]",
          network.body[3:10])
    for side, source in (("row", network.body[-3]), ("column", network.body[-2])):
        factory, = [node for node in source.body if isinstance(node, ast.FunctionDef)]
        evaluate, returned = factory.body
        check("return evaluate", [returned])
        if side == "row":
            check("budget.tick()\nselected = {}\nfor h in range(J):\n"
                  "    offset = sum(widths[g][hh] for hh in range(h))\n"
                  "    block = tuple(bits[offset+j] for j in range(len(w_order[h])))\n"
                  "    subset = _decode_block(block, incidence[g][h], degree_array[g][h])\n"
                  "    if subset is None:\n        return zero\n"
                  "    for i,v in subset:\n        selected.setdefault(i,set()).add(v)\n"
                  "entry = (1,) + (0,) * (ell-1)\nfor i in sorted(test_groups[g]):\n"
                  "    c = incidence_coefficient(system[i], selected.get(i,()),modulus,ell,es,budget)\n"
                  "    entry = truncated_multiply(entry,c,modulus,ell)\nreturn entry",
                  evaluate.body)
        else:
            check("budget.tick()\ncounts = {v:0 for v in variables}\nfor g in range(J):\n"
                  "    offset = sum(widths[gg][h] for gg in range(g))\n"
                  "    block = tuple(bits[offset+j] for j in range(len(w_order[g])))\n"
                  "    subset = _decode_block(block, incidence[g][h], degree_array[g][h])\n"
                  "    if subset is None:\n        return zero\n"
                  "    for _,v in subset:\n        counts[v] += 1\n"
                  "free = sum(1 for v in variables if counts[v] == 0)\n"
                  "return (pow(2,free,modulus),) + (0,)*(ell-1)", evaluate.body)
    check("base, extra = divmod(count, parts)\n"
          "return tuple(base + (1 if i < extra else 0) for i in range(parts))",
          functions["_partition"].body[1:])
    check("sizes = _partition(len(items), parts)\nout, at = [], 0\n"
          "for size in sizes:\n    out.append(tuple(items[at:at+size]))\n    at += size\n"
          "return tuple(out)", functions["_blocks"].body)
    branch = functions["_branch_count"]
    check("a = len(system)\nk_bound = max((len(m) for eq in system for m in eq), default=0)\n"
          "J = 1\nwhile J**4 < n:\n    J += 1\ntest_groups = _blocks(range(a),J)\n"
          "variable_groups = _blocks(free,J)", branch.body[1:7])
    check("size_constant = max(1, -(-max(network.wires, p_from(modulus), ell) // s))\n"
          "receipt = contract(network, s=s, precision=p_from(modulus), ell=ell, "
          "size_constant=size_constant, budget=budget, event_sink=event_sink)",
          branch.body[-2].body[2:4])
    check("accumulator = (0,) * ell", [branch.body[-3]])
    check("return sum(accumulator) % modulus, None", [branch.body[-1]])
    check("accumulator = tuple((x + y) % modulus for x, y in zip(accumulator, "
          "tuple(row[0] for row in receipt['result'])))", [branch.body[-2].body[-1]])
    return f"""-- Generated by scripts/extract_grouped_formulas.py
namespace ModeCount.GroupedSource
def cap (k a ell : Nat) := {bound}
def accepts (total K : Nat) : Prop := {accept}
def precision (n : Nat) := {precision}
end ModeCount.GroupedSource
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    generated = translate(SOURCE.read_text())
    if args.write:
        OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated:
        raise SystemExit("grouped branch expressions differ from source")
    print("PASS_GROUPED_BRANCH_SOURCE")
