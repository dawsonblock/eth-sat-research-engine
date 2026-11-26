"""Check that the count readback expression used in Lean matches recover_count."""
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/cnf.py"
PROOF = ROOT / "proofs_mathlib/ModeCount/SourceCNF.lean"
ARGUMENTS = ("word", "unused", "precision")


def translate(source):
    definitions = [node for node in ast.parse(source).body
                   if isinstance(node, ast.FunctionDef) and node.name == "recover_count"]
    if len(definitions) != 1:
        raise ValueError("expected one recover_count")
    fn = definitions[0]
    args = fn.args
    if (fn.decorator_list or tuple(a.arg for a in args.args) != ARGUMENTS or
            args.defaults or args.posonlyargs or args.kwonlyargs or args.vararg or args.kwarg or
            len(fn.body) != 1 or not isinstance(fn.body[0], ast.Return)):
        raise ValueError("unexpected recover_count signature or control flow")

    def term(node):
        if isinstance(node, ast.Name) and node.id in ARGUMENTS:
            return node.id
        if isinstance(node, ast.Constant) and type(node.value) is int and node.value >= 0:
            return str(node.value)
        if isinstance(node, ast.BinOp) and type(node.op) in (ast.LShift, ast.Mod):
            op = "<<<" if isinstance(node.op, ast.LShift) else "%"
            return f"({term(node.left)} {op} {term(node.right)})"
        raise ValueError("unsupported count recovery expression")

    return "def recover (word unused precision : ℕ) := " + term(fn.body[0].value)


def verify(source, proof):
    lines = [line for line in proof.splitlines() if line.startswith("def recover ")]
    if lines != [translate(source)]:
        raise ValueError("Python count readback differs from the Lean definition")


# Interpret the two Python sorts by extensional set equality. The proof
# operates on signed integers and forgets iteration order on the output.
NORMALIZE_BODY = """\
def normalize(self, budget):
    clauses = set()
    for clause in self.clauses:
        budget.tick(len(clause) + 1)
        terms = set(clause)
        if any(-x in terms for x in terms):
            continue
        if not terms:
            return Formula(self.n, ((),))
        clauses.add(tuple(sorted(terms, key=lambda x: (abs(x), x))))
    return Formula(self.n, tuple(sorted(clauses)))
"""

NORMALIZE_MODEL = """\
def normalizeFrom : List (List ℤ) → Finset (Finset ℤ) → Finset (Finset ℤ)
  | [], acc => acc
  | row :: rest, acc =>
    let terms := row.toFinset
    if ∃ z ∈ terms, -z ∈ terms then normalizeFrom rest acc
    else if terms = ∅ then {∅}
    else normalizeFrom rest (insert terms acc)
"""


def verify_normalize(source, proof):
    formula_classes = [node for node in ast.parse(source).body
                       if isinstance(node, ast.ClassDef) and node.name == "Formula"]
    if len(formula_classes) != 1:
        raise ValueError("expected one Formula class")
    methods = [node for node in formula_classes[0].body
               if isinstance(node, ast.FunctionDef) and node.name == "normalize"]
    if len(methods) != 1 or ast.dump(methods[0]) != ast.dump(ast.parse(NORMALIZE_BODY).body[0]):
        raise ValueError("Formula.normalize differs from its reviewed set semantics")
    if proof.count(NORMALIZE_MODEL) != 1:
        raise ValueError("Lean normalization model differs from its source correspondence")


if __name__ == "__main__":
    verify(SOURCE.read_text(), PROOF.read_text())
    verify_normalize(SOURCE.read_text(), PROOF.with_name("SourceCNFNormalize.lean").read_text())
    print("PASS_CNF_COUNT_RECOVERY_AND_NORMALIZATION_SOURCE")
