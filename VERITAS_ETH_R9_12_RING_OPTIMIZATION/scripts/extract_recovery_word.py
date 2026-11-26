"""Extract the word and rational arithmetic in the Python Hermite recovery loops."""
import argparse
import ast
from hashlib import sha256
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/recovery.py"
OUTPUT = ROOT / "proofs_mathlib/ModeCount/PythonRecoveryWord.lean"
REVIEWED = "1035790946a9c862a5cdc302543b74a0b0b5561d99f039dd61ebca95135ed453"
WEIGHT_SKELETON = "49e13dc9a803a97e8f1fabdd1742d9852922b322312c5e090ac6e34c322b09dc"
OPERATORS = {ast.Add: "+", ast.Mult: "*", ast.BitAnd: "&&&", ast.RShift: ">>>"}


def arithmetic(node, names):
    src = ast.unparse(node)
    if src in names:
        return names[src]
    if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
        return f"({arithmetic(node.left, names)} {OPERATORS[type(node.op)]} {arithmetic(node.right, names)})"
    raise ValueError(f"unsupported recovery expression: {src}")


def rational(node, names):
    key = ast.unparse(node)
    if key in names:
        return names[key]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return str(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return f"(-{rational(node.operand, names)})"
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "Fraction":
        if not node.keywords and len(node.args) == 2:
            return f"({rational(node.args[0], names)} / {rational(node.args[1], names)})"
    operators = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.Pow: "^"}
    if isinstance(node, ast.BinOp) and type(node.op) in operators:
        return f"({rational(node.left, names)} {operators[type(node.op)]} {rational(node.right, names)})"
    raise ValueError(f"unsupported rational recovery expression: {key}")


def weight_functions(source):
    fn, = [n for n in ast.parse(source).body if isinstance(n, ast.FunctionDef) and n.name == "functional"]
    shape = ast.get_source_segment(source, fn)
    def appended(name):
        call, = [n for n in ast.walk(fn) if isinstance(n, ast.Call) and ast.unparse(n.func) == name + ".append"]
        arg, = call.args
        return arg

    horner, = [n.value for n in ast.walk(fn) if isinstance(n, ast.Assign) and
               ast.unparse(n.targets[0]) == "value" and isinstance(n.value, ast.BinOp)]
    def assigned(name):
        return [n.value for n in ast.walk(fn) if isinstance(n, ast.Assign)
                and ast.unparse(n.targets[0]) == name]
    initial, advance = assigned("current")
    tail, = assigned("tail_scale")
    definitions = []
    for name, expr, args, names in (
        ("factor", appended("factor"), "(prev r m k : ℚ)",
         {"factor[-1]": "prev", "ratio": "r", "other.multiplicity": "m", "k": "k"}),
        ("horner", horner, "(value x coefficient : ℚ)",
         {"value": "value", "x": "x", "coefficient": "coefficient"}),
        ("initialWeight", initial, "(outer value : ℚ)", {"at_zero": "outer", "value": "value"}),
        ("tailScale", tail, "(outer x : ℚ) (q : ℕ)", {"at_zero": "outer", "x": "x", "q": "q"}),
        ("advanceWeight", advance, "(current x tail coefficient : ℚ)",
         {"current": "current", "x": "x", "tail_scale": "tail", "inverse[q - j]": "coefficient"}),
    ):
        text = ast.get_source_segment(source, expr)
        if shape.count(text) != 1:
            raise ValueError("expected one weight expression")
        shape = shape.replace(text, f"<{name}>")
        definitions.append(f"def {name} {args} : ℚ := {rational(expr, names)}")
    if sha256(shape.encode()).hexdigest() != WEIGHT_SKELETON:
        raise ValueError("weight construction control flow changed")
    return definitions


def translate(source):
    cls, = [n for n in ast.parse(source).body if isinstance(n, ast.ClassDef) and n.name == "ScaledAccumulator"]
    skeleton = ast.get_source_segment(source, cls)
    methods = {fn.name: fn for fn in cls.body if isinstance(fn, ast.FunctionDef)}
    update, = [n.value for n in ast.walk(methods["add"]) if isinstance(n, ast.Assign)
               and len(n.targets) == 1 and ast.unparse(n.targets[0]) == "row[k]"]
    low, = [n.elt for n in ast.walk(methods["result"]) if isinstance(n, ast.GeneratorExp)
            and isinstance(n.elt, ast.BinOp) and isinstance(n.elt.op, ast.BitAnd)]
    shift, = [n.elt for n in ast.walk(methods["result"]) if isinstance(n, ast.GeneratorExp)
              and isinstance(n.elt, ast.BinOp) and isinstance(n.elt.op, ast.RShift)]
    definitions = []
    for name, node, args in (
        ("update", update, {"row[k]": "old", "scaled": "scaled", "value": "value", "self.mask": "mask"}),
        ("low", low, {"value": "value", "low_bits": "mask"}),
        ("read", shift, {"value": "value", "self.guard": "guardBits"}),
    ):
        expression = ast.get_source_segment(source, node)
        if skeleton.count(expression) != 1:
            raise ValueError("expected one recovery expression")
        skeleton = skeleton.replace(expression, f"<{name}>")
        definitions.append(f"def {name} ({' '.join(args.values())} : ℕ) : ℕ := {arithmetic(node, args)}")
    if sha256(skeleton.encode()).hexdigest() != REVIEWED:
        raise ValueError("recovery accumulator control flow changed")
    definitions.extend(weight_functions(source))
    return ("-- Generated by scripts/extract_recovery_word.py.\nimport Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Rat.Defs\n\n"
            "namespace ModeCount.PythonRecoveryWord\n\n" + "\n\n".join(definitions) +
            "\n\nend ModeCount.PythonRecoveryWord\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    output = translate(SOURCE.read_text())
    if args.write:
        OUTPUT.write_text(output)
    elif OUTPUT.read_text() != output:
        raise SystemExit("recovery arithmetic differs from its Lean definitions")
