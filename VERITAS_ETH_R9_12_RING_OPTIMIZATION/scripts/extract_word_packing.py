"""Check the whole-word packing loops and translate their integer charges."""
import argparse
import ast
import json
from hashlib import sha256
from pathlib import Path

from extract_schedule_kernels import expression

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/word_packing.py"
PACKER = ROOT / "src/veritas/research/manuscript/packing.py"
OUTPUT = ROOT / "proofs_mathlib/ModeCount/PythonWordScore.lean"

MODEL = """
def agreement(labels, first, second, word_count):
    if first == second:
        return word_count
    left = labels.get(first)
    right = labels.get(second)
    if left is None or right is None:
        return 1
    return word_count if left == right else 0

def score(edges, rows, columns, word_count, budget):
    total = diagonal
    for index, (row, column) in enumerate(edges):
        for earlier in range(index):
            budget.tick()
            other_row, other_column = edges[earlier]
            total += contribution
    return total

def best_word(candidates, evaluate):
    words = iter(candidates)
    best = next(words)
    best_score = evaluate(best)
    for word in words:
        trial = evaluate(word)
        if trial < best_score:
            best, best_score = word, trial
    return best, best_score
"""
KEYS = """
def packet_keys(radix, width, height):
    pairs = tuple((lo,hi) for lo in range(radix) for hi in range(lo,radix))
    for pattern in product(pairs, repeat=width):
        equal = sum(lo == hi for lo,hi in pattern)
        for index in range(height >> equal):
            yield pattern,index
"""
CHOOSE = """
for vertex in sorted(network.vertices,key=lambda v:(v.side,v.identity)):
    if not vertex.ports:
        word=(0,)*a
    else:
        def evaluate(candidate):
            budget.tick()
            labels[vertex.side][vertex.identity]=candidate
            return word_score(edges,labels['row'],labels['column'],word_count,budget)
        word,next_score=best_word(product(range(r),repeat=a),evaluate)
        if next_score>score:
            raise ArithmeticError('conditional expectation increased')
        score=next_score
    labels[vertex.side][vertex.identity]=word
"""


def canonical(node):
    return ast.dump(node, include_attributes=False)


# Guard the order of bindings, mutations, guards, packet assembly and return as well.
# Updating this digest requires reviewing the caller against the traversal and inventory.
CONSTRUCT_AST_SHA256 = "3ff5dfb017a82d21cf8a0b8fb01924060d7cf6919fbccd034c34e351a864748a"


def syntax_tree(node):
    if isinstance(node, ast.AST):
        fields = [(name, syntax_tree(value)) for name, value in ast.iter_fields(node)
                  if value is not None and not (isinstance(value, list) and not value)]
        return [type(node).__name__, fields]
    if node is Ellipsis:
        return ["Ellipsis"]
    if isinstance(node, list):
        return [syntax_tree(item) for item in node]
    return node


def caller_digest(ctor):
    stable = json.dumps(syntax_tree(ctor), ensure_ascii=True, separators=(",", ":"))
    return sha256(stable.encode("ascii")).hexdigest()


# NetworkEdges interprets the two owner dictionaries on validated wire IDs.
# Check both the cardinality guard and the little-endian output wire enumeration.
NETWORK_RECORDS = """
@dataclass(frozen=True)
class Vertex:
    side: str
    identity: int
    ports: tuple[int, ...]
    tensor: object


@dataclass(frozen=True)
class Network:
    wires: int
    vertices: tuple[Vertex, ...]

    def __post_init__(self):
        natural(self.wires,'wire count')
        if type(self.vertices) is not tuple:raise ValueError('immutable vertices required')
        seen=set();owners=set()
        for v in self.vertices:
            if type(v) is not Vertex or v.side not in ('row','column') or (v.side,v.identity) in seen:
                raise ValueError('distinct tagged vertex identities required')
            natural(v.identity,'vertex identity');seen.add((v.side,v.identity))
            if type(v.ports) is not tuple or len(v.ports)!=v.tensor.arity:
                raise ValueError('tensor port arity mismatch')
            for e in v.ports:
                natural(e,'edge')
                if e>=self.wires or (v.side,e) in owners:raise ValueError('invalid or repeated wire endpoint')
                owners.add((v.side,e))
        if len(owners)!=2*self.wires:raise ValueError('each wire requires both endpoints')

    @property
    def maximum_degree(self):return max((len(v.ports) for v in self.vertices),default=0)

    def edges(self):
        ends={side:{} for side in ('row','column')}
        for v in self.vertices:
            for e in v.ports:ends[v.side][e]=v.identity
        return tuple((ends['row'][e],ends['column'][e]) for e in range(self.wires))
"""


def check_network(source):
    selected = [n for n in ast.parse(source).body
                if isinstance(n, ast.ClassDef) and n.name in ("Vertex", "Network")]
    if [canonical(n) for n in selected] != [canonical(n) for n in ast.parse(NETWORK_RECORDS).body]:
        raise ValueError("unsupported wire endpoint validation or lookup")


def check_packer(source):
    module = ast.parse(source)
    functions = {n.name: n for n in module.body if isinstance(n, ast.FunctionDef)}
    if canonical(functions["packet_keys"]) != canonical(ast.parse(KEYS).body[0]):
        raise ValueError("unsupported packet inventory")
    loop = ast.parse(CHOOSE).body[0]
    body = functions["construct"].body
    if sum(canonical(node) == canonical(loop) for node in body) != 1:
        raise ValueError("unsupported packing label traversal")
    required = [
        "from veritas.research.eth_packing_v26.packet_bijection import encode_class_offset",
        """@dataclass(frozen=True)
class Packet:
    pattern: tuple[tuple[int,int], ...]
    index: int
    slots: tuple[tuple[int,int], ...]""",
        """@dataclass(frozen=True)
class Layout:
    a: int
    r: int
    rows: object
    columns: object
    packets: tuple[Packet, ...]
    padded_height: int
    variance_scaled: int

    @property
    def L(self): return 1 << self.a

    def labels(self, side): return self.rows if side == 'row' else self.columns""",
        "from .word_packing import best_word, score as word_score",
        "word_count = r**a",
        "score = word_score(edges,labels['row'],labels['column'],word_count,budget)",
        "labels = {side: {} for side in ('row','column')}",
        "edges = network.edges()",
        """for pattern,index in packet_keys(r,a,H):
               budget.tick()
               packets.append(Packet(pattern,index,tuple(sorted(occupied.get((pattern,index),())))))""",
    ]
    statements = {canonical(n) for n in module.body + body}
    if any(canonical(ast.parse(line).body[0]) not in statements for line in required):
        raise ValueError("missing packing primitive binding")
    ctor = functions["construct"]
    if ast.get_docstring(ctor):
        ctor.body.pop(0)
    if caller_digest(ctor) != CONSTRUCT_AST_SHA256:
        raise ValueError("packing constructor differs from the reviewed caller")


READS = {
    "len(edges)": "wireCount", "word_count": "wordCount",
    "agreement(rows, row, other_row, word_count)": "rowAgreement",
    "agreement(columns, column, other_column, word_count)": "columnAgreement",
}


def arithmetic(node, allowed):
    spelling = ast.unparse(node)
    if spelling in READS and READS[spelling] in allowed:
        return ast.copy_location(ast.Name(id=READS[spelling], ctx=ast.Load()), node)
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return node
    if isinstance(node, ast.BinOp):
        left = arithmetic(node.left, allowed)
        if isinstance(node.op, ast.Pow) and canonical(node.right) == canonical(ast.Constant(value=2)):
            return ast.BinOp(left, ast.Mult(), left)
        if isinstance(node.op, (ast.Mult, ast.Add)):
            return ast.BinOp(left, node.op, arithmetic(node.right, allowed))
    raise ValueError(f"unsupported packing arithmetic {spelling}")


def translate(source):
    module = ast.parse(source)
    if ast.get_docstring(module):
        module.body.pop(0)
    for fn in module.body:
        if not isinstance(fn, ast.FunctionDef):
            raise ValueError("unexpected top-level operation")
        if ast.get_docstring(fn):
            fn.body.pop(0)
    targets = [n for n in module.body if n.name == "score"]
    if len(targets) != 1:
        raise ValueError("expected one score function")
    definitions = []
    for field, kind, args in (("diagonal", ast.Assign, ("wireCount", "wordCount")),
                              ("contribution", ast.AugAssign, ("rowAgreement", "columnAgreement"))):
        matches = [n for n in ast.walk(targets[0]) if isinstance(n, kind) and
                   ast.unparse(n.targets[0] if kind is ast.Assign else n.target) == "total"]
        if len(matches) != 1:
            raise ValueError(f"expected one {field} expression")
        node = matches[0]
        code = expression(arithmetic(node.value, args), args)
        definitions.append(f"def {field} : Expr 2 := {code}")
        node.value = ast.Name(id=field, ctx=ast.Load())
    if canonical(module) != canonical(ast.parse(MODEL)):
        raise ValueError("unsupported packing loop or agreement semantics")
    return ("-- Generated by scripts/extract_word_packing.py\nimport ModeCount.NaturalKernel\n\n"
            "namespace ModeCount.WordPackingSource\nopen NaturalKernel\n\n" +
            "\n".join(definitions) + "\n\nend ModeCount.WordPackingSource\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    check_network((PACKER.parent / "model.py").read_text())
    check_packer(PACKER.read_text())
    generated = translate(SOURCE.read_text())
    if args.write:
        OUTPUT.write_text(generated)
    elif OUTPUT.read_text() != generated:
        raise SystemExit("packing arithmetic differs from the checked expressions")
