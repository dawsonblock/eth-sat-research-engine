"""Check correspondence of the two concrete child formulas with the Lean split."""
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/sparsify.py"
PROOF = ROOT / "proofs_mathlib/ModeCount/SourceSparseSplit.lean"

REVIEWED = """
def normalize_antichain(clauses):
    kept = {frozenset(c) for c in clauses}
    kept = {c for c in kept if not any(-x in c for x in c)}
    return frozenset(c for c in kept if not any(d != c and d <= c for d in kept))

def _children(clauses, c, H, budget):
    selected = tuple(C for C in clauses if len(C) == c and H <= C)
    G = frozenset(C for C in clauses if C not in selected)
    petals = {frozenset(C - H) for C in selected}
    units = {frozenset({-lit}) for lit in H}
    child_a = normalize_antichain(set(G) | {H})
    child_b = normalize_antichain(set(G) | petals | units)
    budget.items(len(child_a) + len(child_b), 'sparsification children')
    return child_a, child_b
"""

ANTICHAIN = """def clean (S : ClauseSet) := S.filter fun c => ¬∃ z ∈ c, -z ∈ c
def antichain (S : ClauseSet) :=
  (clean S).filter fun c => ¬∃ d ∈ clean S, d ≠ c ∧ d ⊆ c"""

CHILDREN = r"""def selected (S : ClauseSet) (k : ℕ) (H : Clause) :=
  S.filter fun c => c.card = k ∧ H ⊆ c

def rightSide (S : ClauseSet) (k : ℕ) (H : Clause) :=
  (S \ selected S k H) ∪ (selected S k H).image (fun c => c \ H) ∪
    H.image (fun z => {-z})

def splitA (S : ClauseSet) (k : ℕ) (H : Clause) :=
  antichain (insert H (S \ selected S k H))

def splitB (S : ClauseSet) (k : ℕ) (H : Clause) := antichain (rightSide S k H)"""


def verify(source, model):
    functions = [fn for fn in ast.parse(source).body if isinstance(fn, ast.FunctionDef)]
    for expected in ast.parse(REVIEWED).body:
        matches = [fn for fn in functions if fn.name == expected.name]
        if len(matches) != 1:
            raise ValueError("missing or duplicate sparse split operation")
        fn = matches[0]
        if ast.get_docstring(fn) is not None:
            fn.body.pop(0)
        if ast.dump(fn) != ast.dump(expected):
            raise ValueError(f"{fn.name} differs from the reviewed child equations")
    if model.count(ANTICHAIN) != 1 or model.count(CHILDREN) != 1:
        raise ValueError("Lean child equations differ from the reviewed split")


if __name__ == "__main__":
    verify(SOURCE.read_text(), PROOF.read_text())
    print("PASS_SPARSIFICATION_SPLIT_SOURCE")
