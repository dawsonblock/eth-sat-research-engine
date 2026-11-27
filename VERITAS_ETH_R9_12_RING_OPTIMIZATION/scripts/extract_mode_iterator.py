"""Translate Domain.tuples and Domain.weight into their checked carry-scan model.

The matcher recognizes the budgeted generator's complete control structure.
Only the marked arithmetic operands can vary. The trusted translation models
an uninterrupted run with Python's ordinary list, tuple, range and integers.
"""
import argparse
import ast
import difflib
from pathlib import Path

from extract_schedule_kernels import expression

PROJECT = Path(__file__).resolve().parents[1]
SOURCE = PROJECT / "src/veritas/research/manuscript/modes.py"
WIRES = PROJECT / "src/veritas/research/manuscript/child_wires.py"
MOMENT = PROJECT / "src/veritas/research/manuscript/source_moment.py"
CHILDREN = PROJECT / "src/veritas/research/manuscript/children.py"
PACKING = PROJECT / "src/veritas/research/eth_packing_v26/packet_bijection.py"
OUTPUT = PROJECT / "proofs_mathlib/ModeCount/PythonModeExpressions.lean"

# Marked expressions are read from the source and compiled as NaturalKernel.Expr.
TUPLES = """
def tuples(self):
    beta = [0] * self.size
    used = 0
    while True:
        self.budget.tick()
        self.budget.tuples += 1
        yield tuple(beta)
        for j in range(self.size - 1, -1, -1):
            self.budget.tick()
            weight = self.weight(j)
            if __test < self.point.precision:
                beta[j] += __digit
                used += __advance
                break
            used -= __clear
            beta[j] = 0
        else:
            return
"""
WEIGHT = "def weight(self, index): return __index"
# The rank decoder and its inverse below correspond to DirectedLayout.Layout.decode
# and packet_index. Payload annotations are outside this integer/list fragment.
MODE_RECORD = """
@dataclass(frozen=True)
class Mode:
    packet: int
    tile: int
    exponent: int
    source: int
    target: int
    first_weight: int = 1
    @property
    def weight(self):
        return self.exponent+self.first_weight
"""
MODE = """
def mode(self, index):
    if not 0 <= index < self.size:
        raise IndexError('mode index')
    b, channel = divmod(index, self.per_weight)
    packet_index, y0 = divmod(channel, self.B)
    pid = self.active_packets[packet_index]
    pair = self.layout.packets[pid].pattern[self.point.coordinate]
    bit = (y0 >> self.point.coordinate) & 1
    return Mode(pid, y0, b, pair[1-bit], pair[bit], self.first_weight)
"""
PACKET_MODES = """
def packet_modes(self, pid, beta, budget=None):
    if pid not in self.packet_rank:
        return
    budget = self.budget if budget is None else budget
    start = self.packet_rank[pid]*self.B
    for b in range(self.exponent_count):
        for y0 in range(self.B):
            budget.tick()
            index = b*self.per_weight+start+y0
            if beta[index]:
                yield self.mode(index), beta[index]
"""
DOMAIN_INIT = """
def __init__(self, layout, point, budget, *, strong_weights=False):
    if type(strong_weights) is not bool:
        raise ValueError("strong_weights must be Boolean")
    if layout.L != point.L:
        raise ValueError("packet and point widths differ")
    self.first_weight = layout.a+1-point.coordinate if strong_weights else 1
    self.exponent_count = max(0, point.precision-self.first_weight)
    self.layout, self.point, self.budget = layout, point, budget
    self.B = 1 << (point.coordinate+1)
    self.active_packets = tuple(k for k,p in enumerate(layout.packets)
        if p.pattern[point.coordinate][0] != p.pattern[point.coordinate][1])
    self.packet_rank = {pid:k for k,pid in enumerate(self.active_packets)}
    self.per_weight = len(self.active_packets)*self.B
    self.size = self.per_weight*self.exponent_count
    budget.items(self.size, 'complete exponent vector')
"""
WIRE_IDS = """
def child_wire_ids(wires, groups, owners, group):
    return {(side, edge): index for index, (side, edge) in enumerate(
        (side, edge) for side in ("row", "column") for edge in range(wires)
        if groups[side, owners[side, edge]] == group)}
"""
FIELDS = {"__test", "__digit", "__advance", "__clear", "__index"}
LOCALS = ("used", "weight", "digit")
INDEX = ("index", "perWeight", "firstWeight")


def match(pattern, actual, terms):
    if isinstance(pattern, ast.Name) and pattern.id in FIELDS:
        terms[pattern.id] = actual
    elif type(pattern) is not type(actual):
        raise ValueError("unsupported iterator control structure")
    elif isinstance(pattern, list):
        if len(pattern) != len(actual):
            raise ValueError("unexpected iterator statements")
        for a, b in zip(pattern, actual):
            match(a, b, terms)
    elif isinstance(pattern, ast.AST):
        for name, child in ast.iter_fields(pattern):
            match(child, getattr(actual, name), terms)
    elif pattern != actual:
        raise ValueError(f"unsupported iterator operand {actual!r}")


def operand(node, index):
    # Only these specific reads have semantics in the model. Block synthetic
    # names before normalizing to keep Python names distinct from model slots.
    reads = {"index": "index", "self.per_weight": "perWeight",
             "self.first_weight": "firstWeight"} if index else {
                 "used": "used", "weight": "weight", "beta[j]": "digit"}
    spelling = ast.unparse(node)
    if spelling in reads:
        return ast.copy_location(ast.Name(id=reads[spelling], ctx=ast.Load()), node)
    if isinstance(node, ast.BinOp):
        allowed = isinstance(node.op, (ast.Add, ast.Mult)) or (
            index and isinstance(node.op, ast.FloorDiv) and ast.unparse(node.right) == "self.per_weight")
        if not allowed:
            raise ValueError(f"unsupported iterator operation {spelling}")
        return ast.copy_location(ast.BinOp(operand(node.left, index), node.op,
                                           operand(node.right, index)), node)
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return node
    raise ValueError(f"unsupported iterator arithmetic {spelling}")


def translate(source):
    module = ast.parse(source)
    for node in module.body:
        if isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            continue
        if ast.unparse(node) == "from dataclasses import dataclass":
            continue
        if isinstance(node, ast.ClassDef) and node.name in {"Mode", "Domain"}:
            continue
        raise ValueError("unexpected top-level statement in mode module")
    classes = [n for n in module.body
               if isinstance(n, ast.ClassDef) and n.name == "Domain"]
    if len(classes) != 1:
        raise ValueError("expected one Domain class")
    records = [n for n in module.body if isinstance(n, ast.ClassDef) and n.name == "Mode"]
    if len(records) != 1:
        raise ValueError("expected one Mode record")
    match(ast.parse(MODE_RECORD).body[0], records[0], {})
    cls = classes[0]
    if cls.bases or cls.keywords or cls.decorator_list or any(not isinstance(n, ast.FunctionDef) for n in cls.body):
        raise ValueError("unsupported Domain class definition")
    names = [fn.name for fn in cls.body]
    if sorted(names) != sorted(("__init__", "mode", "packet_modes", "weight", "tuples", "count")):
        raise ValueError("unexpected Domain method set")
    terms = {}
    for name, template in (("tuples", TUPLES), ("weight", WEIGHT), ("__init__", DOMAIN_INIT),
                           ("mode", MODE), ("packet_modes", PACKET_MODES)):
        methods = [n for n in classes[0].body if getattr(n, "name", None) == name]
        if len(methods) != 1 or not isinstance(methods[0], ast.FunctionDef):
            raise ValueError(f"expected one {name} method")
        fn = methods[0]
        if ast.get_docstring(fn) is not None:
            fn.body = fn.body[1:]
        match(ast.parse(template).body[0], fn, terms)
    definitions = []
    for key, node in terms.items():
        index = key == "__index"
        term = expression(operand(node, index), INDEX if index else LOCALS)
        definitions.append(f"def {key[2:]} : Expr 3 := {term}")
    return ("-- Generated by scripts/extract_mode_iterator.py\n"
            "import ModeCount.NaturalKernel\n\nnamespace ModeCount.IteratorSource\n"
            "open NaturalKernel\n\n" + "\n".join(definitions) +
            "\n\nend ModeCount.IteratorSource\n")


def check_point_traversal(source):
    functions = {n.name: n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef)}
    module = ast.parse(source)
    required_imports = {"from .child_wires import child_wire_ids", "from .source_moment import source_moment"}
    if not required_imports.issubset({ast.unparse(n) for n in module.body if isinstance(n, ast.ImportFrom)}):
        raise ValueError("missing verified child primitive import")
    child = functions["child"]
    recipes = [n for n in module.body if isinstance(n, ast.ClassDef) and n.name == "PacketTensor"]
    if len(recipes) != 1:
        raise ValueError("expected one packet recipe")
    entry, = [n for n in recipes[0].body if isinstance(n, ast.FunctionDef) and n.name == "entry"]
    for caller, primitive, call in (
        (child, "child_wire_ids", "child_wire_ids(network.wires, groups, owners, group)"),
        (entry, "source_moment", "source_moment(self.columns, xs, mode.tile, self.domain.B, mode.exponent, r.p)"),
    ):
        sites = [n for n in ast.walk(caller) if isinstance(n, ast.Call)
                 and isinstance(n.func, ast.Name) and n.func.id == primitive]
        if len(sites) != 1:
            raise ValueError(f"expected one {primitive} call")
        match(ast.parse(call, mode="eval").body, sites[0], {})
    fn = functions["point_contraction"]
    template = ast.parse("""
def point_contraction(network,layout,domain,ring,solve_child,*,require_bounds=True,delta=None):
    if require_bounds:
        D = layout.L >> domain.point.coordinate
        if domain.per_weight*D > 6*network.wires:
            raise ArithmeticError('mode multiplicity bound failed')
    total = ring.zero
    for beta in domain.tuples():
        term = ring.one
        for group in range(layout.r):
            ring.budget.tick()
            descendant = child(network,layout,domain,beta,group,
                               require_bounds=require_bounds,delta=delta)
            term = ring.mul(term,solve_child(descendant,ring.p))
        total = ring.add(total,term)
    return total
""").body[0]
    if ast.get_docstring(fn) is not None:
        fn.body = fn.body[1:]
    match(template, fn, {})


def check_slot_encoder(source):
    """Check the two assignments defining the pattern and the full slot loop."""
    module = ast.parse(source)
    funcs = {n.name: n for n in module.body if isinstance(n, ast.FunctionDef)}
    record, = [n for n in module.body if isinstance(n, ast.ClassDef) and n.name == "PacketAddress"]
    if ast.get_docstring(record) is not None:
        record.body.pop(0)
    match(ast.parse("""@dataclass(frozen=True, order=True)
class PacketAddress:
    pattern: tuple[tuple[int, int], ...]
    packet: int
    slot: int
""").body[0], record, {})
    pattern = ast.parse("""
pattern = tuple((min(x,y), max(x,y)) for x,y in zip(row,column))
equal_coordinates = tuple(i for i,(x,y) in enumerate(pattern) if x==y)
return pattern,equal_coordinates
""").body
    match(pattern, funcs["_pattern_and_equal_coordinates"].body, {})
    expected = ast.parse("""
pattern, equal_coordinates = _pattern_and_equal_coordinates(row, column)
copies = 1 << len(equal_coordinates)
packet, copy_index = divmod(offset,copies)
slot = 0
copy_rank = 0
for coordinate, ((low,high),row_symbol,col_symbol) in enumerate(zip(pattern,row,column)):
    if low != high:
        bit = int(row_symbol > col_symbol)
    else:
        bit = (copy_index >> copy_rank) & 1
        copy_rank += 1
    slot |= bit << coordinate
return PacketAddress(pattern,packet,slot)
""").body
    fn = funcs["encode_class_offset"]
    checked_inputs = ast.parse("""
_validate_dimensions(radix, width, padded_height)
row, column = _validate_words(row, column, radix, width)
if type(offset) is not int or not 0 <= offset < padded_height:
    raise ValueError("offset outside padded class")
""").body
    body = fn.body[1:] if ast.get_docstring(fn) is not None else fn.body
    match(checked_inputs + expected, body, {})


def check_moment(source):
    module = ast.parse(source)
    if ast.get_docstring(module) is not None:
        module.body = module.body[1:]
    expected = ast.parse("""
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


def source_moment(columns,bits,tile,width,exponent,precision):
    mask = (1 << precision) - 1
    value = 0
    for (slot,_),bit in zip(columns,bits):
        if slot % width == tile:
            offset = (slot-tile)//width
            value = (value + _masked_power(offset,exponent,mask)*bit) & mask
    return value
""")
    match(expected, module, {})


def check_wire_ids(source):
    module = ast.parse(source)
    if ast.get_docstring(module) is not None:
        module.body = module.body[1:]
    match(ast.parse(WIRE_IDS), module, {})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check_wire_ids(WIRES.read_text())
    check_slot_encoder(PACKING.read_text())
    check_point_traversal(CHILDREN.read_text())
    check_moment(MOMENT.read_text())
    expected = translate(SOURCE.read_text())
    if args.write:
        OUTPUT.write_text(expected)
    elif OUTPUT.read_text() != expected:
        raise SystemExit("".join(difflib.unified_diff(OUTPUT.read_text().splitlines(True),
                                                      expected.splitlines(True))))
