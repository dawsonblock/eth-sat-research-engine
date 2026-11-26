"""Extract the integer expressions of the manuscript field search into Lean."""
import argparse
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUTPUT = ROOT / "proofs_mathlib/ModeCount/FieldSearchExpressions.lean"


def functions(source, *, arithmetic):
    module = ast.parse(source)
    bound = {}
    for node in module.body:
        if isinstance(node, ast.FunctionDef):
            if node.name in bound or node.decorator_list:
                raise ValueError("redefined or decorated field function: " + node.name)
            bound[node.name] = node
        elif isinstance(node, ast.Expr) and isinstance(node.value, ast.Constant) and isinstance(node.value.value, str):
            continue
        elif arithmetic:
            raise ValueError("unexpected binary arithmetic module statement")
        elif isinstance(node, (ast.Import, ast.ImportFrom, ast.ClassDef)):
            continue
        else:
            demand(node, "_native_mul = _select_native_multiplier()")
    if not arithmetic:
        imports = [node for node in module.body if isinstance(node, ast.ImportFrom)
                   and any(n.name in ("is_irreducible", "pow_mod") for n in node.names)]
        if len(imports) != 1:
            raise ValueError("unexpected binary arithmetic imports")
        demand(imports[0], "from veritas.research.eth_arithmetic.gf2 import is_irreducible, pow_mod")
    return bound


def expr(node):
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
        return str(node.value)
    if isinstance(node, ast.BinOp):
        op = {ast.LShift: "<<<", ast.BitOr: "|||", ast.BitXor: "^^^",
              ast.Mod: "%", ast.FloorDiv: "/", ast.Sub: "-"}[type(node.op)]
        return f"({expr(node.left)} {op} {expr(node.right)})"
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        op = {ast.Eq: "=", ast.NotEq: "≠", ast.Lt: "<", ast.Gt: ">"}[type(node.ops[0])]
        return f"({expr(node.left)} {op} {expr(node.comparators[0])})"
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return "(" + " ∧ ".join(map(expr, node.values)) + ")"
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        if node.func.id == "multiply_mod":
            a, b, f = map(expr, node.args)
            return f"(mulMod {a} {b} {f})"
        if node.func.id == "gcd":
            a, b = map(expr, node.args)
            return f"(gcdSteps {b}.size {a} {b})"
    raise ValueError("unsupported field expression: " + ast.dump(node))


def demand(node, expected):
    if ast.dump(node) != ast.dump(ast.parse(expected).body[0]):
        raise ValueError("field control flow changed at " + ast.unparse(node))


def extract(gf_source, ring_source):
    gf = functions(gf_source, arithmetic=True)
    ring = functions(ring_source, arithmetic=False)
    # The extracted calls are interpreted by BinaryPolynomial and FieldInverse.
    # Bind all value updates, exits, argument order, and modulus validation.
    kernels = {
        "degree": ("a", ["return a.bit_length()-1"]),
        "mod": ("a,f", [
            'if f<1: raise ValueError("invalid modulus polynomial")',
            "d=degree(f)", "while a and degree(a)>=d: a ^= f << (degree(a)-d)", "return a"]),
        "multiply_mod": ("a,b,f", [
            "z=0", "while b:\n if b&1: z^=a\n b>>=1\n a<<=1", "return mod(z,f)"]),
        "gcd": ("a,b", ["while b: a,b=b,mod(a,b)", "return a"]),
        "pow_mod": ("a,n,f", ['if n<0: raise ValueError("exponent must be nonnegative")', "z=1",
            "while n:\n if n&1:z=multiply_mod(z,a,f)\n a=multiply_mod(a,a,f)\n n>>=1", "return z"]),
    }
    for name, (args, statements) in kernels.items():
        node = gf[name]
        if ast.unparse(node.args).replace(" ", "").replace(":int", "") != args:
            raise ValueError("unexpected binary field arguments: " + name)
        for actual, expected in zip(node.body, statements, strict=True):
            demand(actual, expected)
    choose = ring["choose_polynomial"].body
    loop = choose[2]
    if len(choose) != 4 or not isinstance(loop, ast.For) or len(loop.body) != 3 or loop.orelse:
        raise ValueError("unsupported defining-polynomial search")
    demand(choose[0], "natural(degree, 'extension degree', 1)")
    demand(choose[1], "budget.bits(degree + 1, 'defining polynomial')")
    demand(choose[3], "raise ArithmeticError('irreducible polynomial existence contradicted')")
    demand(loop.body[0], "budget.tick(degree*degree)")
    demand(loop.body[2], "if is_irreducible(f): return f")
    if ast.unparse(loop.iter) != "range(1, 1 << degree, 2)" or ast.unparse(loop.target) != "low":
        raise ValueError("unexpected candidate order")
    rabin = gf["is_irreducible"].body
    if len(rabin) != 6:
        raise ValueError("unsupported irreducibility body")
    for node, expected in zip(rabin[:4], [
        "d=degree(f)", "if d<1 or ((f&1)==0 and f!=2) or (f>>d)!=1: return False",
        "x=mod(2,f)", "y=x"], strict=True):
        demand(node, expected)
    demand(rabin[-1], "return y == x")
    steps = rabin[4]
    if (not isinstance(steps, ast.For) or ast.unparse(steps.iter) != "range(1, d + 1)"
            or ast.unparse(steps.target) != "k" or len(steps.body) != 2 or steps.orelse):
        raise ValueError("unexpected Frobenius iteration")
    square, guard = steps.body
    if (not isinstance(guard, ast.If) or guard.orelse or len(guard.body) != 1
            or not isinstance(guard.body[0], ast.If) or guard.body[0].orelse
            or len(guard.body[0].body) != 1):
        raise ValueError("unexpected gcd guard")
    demand(guard.body[0].body[0], "return False")
    for assignment, name in [(square, "y"), (loop.body[1], "f")]:
        if not isinstance(assignment, ast.Assign) or [ast.unparse(n) for n in assignment.targets] != [name]:
            raise ValueError("unexpected field assignment")
    return f"""-- Generated from choose_polynomial and is_irreducible by scripts/extract_field_search.py
import ModeCount.BinaryPolynomial

namespace ModeCount.FieldSourceExpr
open BinaryPolynomial

def candidate (degree low : ℕ) := {expr(loop.body[1].value)}
def square (y f : ℕ) := {expr(square.value)}
def due (d k : ℕ) : Bool := decide {expr(guard.test)}
def reject (y x f : ℕ) : Bool := decide {expr(guard.body[0].test)}

end ModeCount.FieldSourceExpr
"""


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = extract((ROOT / "src/veritas/research/eth_arithmetic/gf2.py").read_text(),
                     (ROOT / "src/veritas/research/manuscript/ring.py").read_text())
    if args.write:
        OUTPUT.write_text(result)
    elif OUTPUT.read_text() != result:
        raise SystemExit("field search expressions differ from the Lean source")
    print("PASS_FIELD_SEARCH_EXTRACTION")
