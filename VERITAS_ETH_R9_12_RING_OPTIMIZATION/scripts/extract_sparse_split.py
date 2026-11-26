"""Check the selector, child formulas and DFS order against the reviewed source."""
import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "src/veritas/research/manuscript/sparsify.py"
PROOF = ROOT / "proofs_mathlib/ModeCount/SourceSparseSplit.lean"

TRAVERSAL = PROOF.with_name("SparseTraversal.lean")
PARAMETER = PROOF.with_name("SparseParameter.lean")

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

REVIEWED += """
def select_M(k, sigma_num, sigma_den, budget):
    natural(k, 'clause width bound', 2)
    natural(sigma_num, 'sigma numerator', 1)
    natural(sigma_den, 'sigma denominator', 1)
    gamma = 4 * sum(3 ** j for j in range(k - 1))  # = 2*(3^{k-1}-1)
    M = 1
    while M < gamma:
        M *= 2
    while True:
        budget.tick(k + 1)
        C = 4 * sum((3 * M) ** j for j in range(k - 1))
        h = (4 * C * M - 1).bit_length()  # exact ceil(log2(4CM))
        if gamma * h * sigma_den <= M * sigma_num:
            return M
        M *= 2
        budget.bits(M.bit_length() + 1, 'sparsification parameter')

def _deg_c(clauses, c, H, budget):
    budget.tick(len(clauses))
    return sum(1 for C in clauses if len(C) == c and H <= C)

def _find_violation(clauses, M, budget):
    for c in sorted({len(C) for C in clauses}):
        if c < 2:
            continue
        subsets = set()
        for C in clauses:
            if len(C) != c:
                continue
            budget.tick(1 << c)
            for r in range(1, c):
                subsets.update(frozenset(comb) for comb in combinations(sorted(C), r))
        budget.items(len(subsets), 'candidate shared subsets')
        for size in range(c - 1, 0, -1):
            for H in sorted((s for s in subsets if len(s) == size),
                            key=lambda s: sorted(s)):
                if _deg_c(clauses, c, H, budget) >= M ** (c - size):
                    return c, H
    return None

def sparsification_leaves(clauses, k, sigma_num, sigma_den,
                          *, limits=Limits(), budget=None):
    budget = Budget(limits) if budget is None else budget
    M = select_M(k, sigma_num, sigma_den, budget)
    stack = [normalize_antichain(set(map(frozenset, clauses)))]
    nodes = 0
    while stack:
        budget.tick(len(stack))
        nodes += 1
        budget.items(nodes, 'sparsification nodes')
        formula = stack.pop()
        found = _find_violation(formula, M, budget)
        if found is None:
            yield formula
            continue
        child_a, child_b = _children(formula, found[0], found[1], budget)
        stack.extend((child_a, child_b))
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


def verify_traversal(model):
    # The Python candidate loop builds subsets by width. The proof enumerates
    # their union and sorts by this equivalent lexicographic priority.
    snippets = (
        "(S.biUnion fun C => C.powerset.image (fun H => (C.card,H))).filter",
        "0 < H.card ∧ H.card < c ∧ M^(c-H.card) ≤ (selected S c H).card",
        "(p.1 : ℤ) :: ((p.1-p.2.card : ℕ) : ℤ) :: p.2.sort",
        "((candidates S M).toList.mergeSort (fun p q => decide (priority p ≤ priority q))).head?",
        "walk value M hm (splitB S c H::splitA S c H::tail)",
    )
    for snippet in snippets:
        if model.count(snippet) != 1:
            raise ValueError(f"Lean traversal differs at {snippet!r}")


def verify_parameter(model):
    for equation in (
        "def gamma (k : ℕ) := 4 * ∑ j ∈ range (k-1), 3^j",
        "def cost (k M : ℕ) := 4 * ∑ j ∈ range (k-1), (3*M)^j",
        "def bits (k M : ℕ) := (4*cost k M*M-1).size",
        "gamma k ≤ 2^t ∧ gamma k * bits k (2^t) * den ≤ 2^t * num",
        "Nat.find (exists_trial k num den hn)",
    ):
        if model.count(equation) != 1:
            raise ValueError(f"Lean parameter search differs at {equation!r}")


if __name__ == "__main__":
    verify(SOURCE.read_text(), PROOF.read_text())
    verify_traversal(TRAVERSAL.read_text())
    verify_parameter(PARAMETER.read_text())
    print("PASS_SPARSIFICATION_SPLIT_SOURCE")
