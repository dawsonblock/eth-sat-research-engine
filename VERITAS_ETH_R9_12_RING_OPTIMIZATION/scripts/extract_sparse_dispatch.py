"""Bind the tested count-manuscript call path to its Lean branch selector."""
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CNF = ROOT / "src/veritas/research/manuscript/cnf.py"
PROOF = ROOT / "proofs_mathlib/ModeCount/SourceSparseDispatch.lean"

SOURCE_BRANCH = """\
def _manuscript_branch(n, m):
    if n < 20:
        return 'BOUNDED_SIZE', None
    lam = (n - 1).bit_length()
    nu = (lam - 1).bit_length()
    if m <= n * nu:
        return 'CLAUSE_NETWORK', nu
    return 'PARITY_QUERIES', nu
"""

# Verify both the metric's origin (input clauses) and that the chosen branch
# controls the numerical call with the supplied budget.
SOURCE_CALL = """\
def count_manuscript(formula, *, limits=Limits(), budget=None, event_sink=None):
    m = len(formula.clauses)
    branch, nu = _manuscript_branch(formula.n, m)
    if branch == 'CLAUSE_NETWORK':
        result = count_fixed_density(formula, limits=limits, budget=budget,
                                     event_sink=event_sink, max_density=nu)
    else:
        result = count(formula, limits=limits, budget=budget, event_sink=event_sink)
    return dict(result, manuscript_branch=branch, declared_clause_count=m,
                manuscript_clause_limit=None if nu is None else formula.n * nu)
"""

MODEL_BRANCH = """\
def selectBranch (n m : ℕ) : CountBranch :=
  if n < 20 then .bounded
  else
    let lam := (n - 1).size
    let nu := (lam - 1).size
    if m ≤ n * nu then .clause else .parity
"""


def verify(source, proof):
    functions = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef)]
    for specification in (SOURCE_BRANCH, SOURCE_CALL):
        expected = ast.parse(specification).body[0]
        candidates = [fn for fn in functions if fn.name == expected.name]
        if len(candidates) != 1:
            raise ValueError("missing or duplicate selector function")
        fn = candidates[0]
        if ast.get_docstring(fn) is not None:
            fn.body.pop(0)
        if ast.dump(fn) != ast.dump(expected):
            raise ValueError(f"{fn.name} differs from the reviewed dispatcher")
    if proof.count(MODEL_BRANCH) != 1:
        raise ValueError("Lean branch selector differs from the reviewed model")


if __name__ == "__main__":
    verify(CNF.read_text(), PROOF.read_text())
    print("PASS_MANUSCRIPT_SAT_DISPATCH_SOURCE")
