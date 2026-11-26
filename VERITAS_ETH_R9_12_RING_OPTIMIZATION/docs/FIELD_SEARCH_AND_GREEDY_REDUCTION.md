# Field construction and greedy parity checks

The fixed-density DIMACS count selects its extension polynomial by a finite integer search. Run the proof gate from this directory's parent with `bash scripts/check_mode_count_lean.sh`. Run `python3 scripts/export_contraction_proofs.py --output-dir <new-directory>` to export the declaration dependencies and replay them through lean4lean. The gate pins the Lean toolchain in `proofs_mathlib/lean-toolchain`.

## Field selection and arithmetic

* `ModeCount.FieldControl.source_spec` identifies the result of the short-circuiting odd-word scan with the first polynomial passing all the Frobenius and proper-divisor tests. `FieldSearch.criterion` proves the test equivalent to irreducibility for a polynomial of the prescribed positive degree. `FieldSearch.found` proves existence on the actual candidate interval for every solver size of at least two. The existence proof can use classical mathematics. The selected index itself is computed by a Lean program on natural numbers.
* `BinaryPolynomial.remainder_spec`, `product_spec`, and `gcd_spec` interpret bit shifts and XOR as operations in the polynomial ring over the two-element field. Leading-bit cancellation strictly reduces the current remainder width. For the admitted odd words, `FieldControl.candidate_guards` also verifies the initial degree, constant bit, and top-bit checks.
* `scripts/extract_field_search.py` extracts the candidate expression, modular square, divisor guard, and rejection expression from the Python source. It checks the five arithmetic loop bodies against their reviewed statement shapes. This is a source drift check. It relies on Python's integer, control-flow, and import semantics.
* `FieldInverse.inverse_unit` proves that the binary exponentiation seed followed by Newton updates produces a multiplicative inverse in the requested quotient. Each update may round the power-basis coefficients at its new precision. The theorem requires the input parity word and modulus word to represent the stated residue polynomials.
* `FieldBudget.selection_cost` bounds the entire field scan in an explicit register cost model. A word operation is charged by width, modular products include both the multiplication and reduction loops, and the stage charge allows a GCD at every step. Sequential phases release their scratch space. The bound covers the arithmetic payload. Python object headers, allocator behavior, callbacks, and certificate storage have separate costs.

## General tensor inputs

`ModeCount.BaseRoot.exact_contraction` proves equality in the original ring
`(ℤ/2^pℤ)[V]/(V^ell)` for arbitrary tables on a validated ordered bipartite network.
The inputs are the tables, wire identities, port orders, positive precision and jet length,
size parameters with `2 ≤ s` and `m ≤ K*s`, and the mode-weight policy.
The model picks the field polynomial, lifts every input coefficient, runs the ordered
root contraction, and reads the constant extension-field coordinate of each jet coefficient.
The proof covers both root dispatch branches, including direct enumeration when
the recursion preflight falls back. It uses no caller-supplied field or recursive identity.
Its equality holds at every admitted size. Runtime and storage bounds for those branches
and refinement to the mutable executable are separate obligations.

## Arbitrary-density reduction

`ClauseParity.clause_value` proves the signed-clause expansion evaluates to its violation indicator, including repeated variables. `ClauseParity.row_equation` proves that cancelling repeated monomials preserves each parity equation.

For the manuscript's greedy-hash lemma, `GreedyHashes.accepted_exact` counts ordered clause choices and all coefficient-bit choices. Repeated indices retain their multiplicity. `GreedyHashes.greedy_exact` proves exactness after three rows per variable for any complete candidate order and exact common-zero score, given the initial survivor-distance bound. The choice of a minimum uses the score alone. The proof counts false survivors only to analyze the selected row.

`TannerDistance.shortened` derives the required threshold for shortened codewords from local-code loads and a cut mixing inequality on an occurrence-indexed multigraph. The constructed matrix satisfies these hypotheses by the local-code search, Walsh mixing and coordinate-shortening proofs described below. The variable-dependent node bound is derived below.

## Qualification

`FixedDensityProgram.exact_count` is a theorem about the Lean counting model. The Python and C++ executable still needs an end-to-end refinement for the mutable recursion, entry callbacks, all arithmetic representations, and resource exceptions. Whole-program bit time and peak live space remain open. The register ledger and bounds on call counts discharge different portions of that obligation. Portable certificate replay establishes results on its recorded inputs.

## Returning canonical words

`BaseRoot.word_correct` determines every extension coordinate of the ordered
root result. The constant coordinate is the corresponding input-ring coefficient
and each positive extension coordinate is zero. `BaseRoot.result_guard` applies
this to the Python postcondition that scans the tails of the returned rows.
`NativeCoordinates.leaf_word` identifies each integer emitted by the modeled
C++-backed leaf with the canonical coordinate of direct contraction. The result
covers both native integer paths and arbitrary positive jet lengths.

## Leaf arithmetic costs

`NativeLeafCost.leaf` evaluates the same array fold as `NativeJet.direct` and
carries work alongside each intermediate value. The schoolbook register model
charges multiply-accumulates and tap visits using bounded operand widths. The
jet multiplication visits exactly $\ell(\ell+1)/2$ scalar pairs. The leaf
bound prices these calls for every vertex at every assignment and adds the
cost of the entry callbacks at the positions where they are invoked.
`scheduled_leaf` supplies the exponential factor from the source leaf cutoff.
`reachable_payload` bounds the bits in the modeled jet arrays and scalar
scratch slots at a reachable precision. Interpreter dispatch, allocation,
representation conversion, event sinks, active-frame storage, and callback
implementations require separate accounting.

## Sparse common-zero scores

`SparseQueryValue.stored_exact_count` proves that the full sum over one
incidence subset per equation counts the common zeros of any finite system
of multilinear binary equations. The proof derives the finite binomial
indicator and its parity value, inverts each local subset sum, and counts
assignments extending the union of chosen variables. Truncation is justified
by factoring a two from every marked quadratic. Substitution of $2V$ then
recovers the ordinary stored jet coefficients. Evaluating their canonical
representative at one gives the integer read by the branch accumulator.

`SparseDivision.expansion_correct` relates a high-to-low integer scan to
successive polynomial division by $Y^2-Y$. `SparseSubsetIndex.wire_sum`
proves the lexicographic Boolean indexing of a single block, including padding.
`SparseGreedyCount.exact_count` uses the proved sparse sum for each greedy
score. For this earlier specialization, the initial-distance premise follows from a single violation
when the number of clauses is at most the candidate length.
`SparseGreedyCount.signed_count` applies that case to signed clauses over all
declared variables. The result holds for any complete candidate order.

Run `PYTHONPATH=src python3 scripts/check_sparse_kernels.py` after the Lean
build to compare the executable Lean division and subset decoders with Python.
The source gate extracts the root suffix scan, inner jet-loop bound, and
binary subset width.

## From degree arrays to a recursive contraction

For a system of `a` normalized binary polynomial equations with monomial
degree at most `k`, the producer keeps incidence tuples with total size at most
`k * (a + 2 * (ell - 1))`. `SparseDegreeCutoff.omitted_product` proves that
every individual product beyond that bound vanishes. An affine remainder
costs at most one copy of the input degree. Each quadratic costs at most two
copies and raises jet order by one. Multiplication adds incidence degrees
across rows, and jet order `ell` vanishes in the quotient ring.

`SparseGroupedWords.fiber_sum` proves that at a fixed array of cardinalities
every valid incidence mask contributes exactly once. Padding codes contribute
zero. `SparseGroupedNetwork.recursive_array_correct` constructs the ordered
parent with one wire per bit, evaluates each vertex from its incident ports,
and uses `BaseRoot.exact_contraction` for the numerical value. The column
factors count unused free variables in disjoint groups. The order in each
block and the physical wire numbering in `SparseBranchProgram` follow the
source row-major and little-endian conventions.

`SparseBranchProgram.exact_count` composes the complete degree scan, padded
decoding, local tensor entries, ordered recursive contraction and final read.
It works for every finite normalized system and every grouping of its rows
and variables, at a precision of at least one bit more than the number of
free variables. `SparseSourceGroups.exact_count` instantiates this result with
the first positive `J` such that `J^4 ≥ n`, allocating one extra element to
each of the first remainder blocks in both partitions.
`SparseHeavyBranches.exact_count` proves that substituting a
fixed-variable assignment, folding coincident monomials by parity, and
adding the branch results at the original precision recovers the full count.
This holds for any partition into fixed and free variables and either
degree-admission decision. `SparseGroupedGreedy.signed_count` instantiates
the previously proved signed-CNF case with these grouped recursive scores
for positive `n` and `P`, `m ≤ P`, and a complete nonempty candidate order.

The Python odometer visits the full rectangular range before filtering.
`SparseArrayScan.next_at` verifies the rightmost-first carry and overflow.
`SparseScanCost.scan_charge` counts the source policy charge for every array
visited, including rejections. Source extraction checks the cap, comparison,
precision, counter logic, block decoding, local entry expressions and
accumulator. Run `python3 scripts/extract_grouped_formulas.py` to check them.

The remaining obligations include a refinement of the entire live Python/C++
execution and global bit-time and peak working-space bounds.
The scan charge measures this one loop. It excludes incidence construction,
entry evaluation, recursive work, and proof storage.

## Terminating disjoint sparsification

The Python generator selects a core by increasing clause width, decreasing
core size, and lexicographic literal order. Lean models this by sorting the
same finite candidate set. `SparseTraversal.picked_priority` proves that
the first candidate has minimum priority. `SparseParameter.first_trial`
identifies the first eligible power of two in the parameter search, including
its integer bit-length stopping rule. For tolerance numerator one and
denominator `den`, put `F = gamma(k)*den*(5+3*k)+gamma(k)+1`.
`selected_bound` proves that the selected parameter is at most
`16*F*(F.size+1)`, where `F.size` is its bit length.

Write `R` for the number of literal occurrences after the initial antichain
normalization. Suppose a chosen core has size `b` and occurs in `t`
selected clauses of width `c`. The first child replaces `t*c` literal
slots by at most `b`. The second replaces them by at most
`t*(c-b)+b`. Since `b>0` and `t≥2`, each child strictly decreases
the measure. This argument allows overlapping petals. The original input
bounds `R` even with duplicates, tautologies or empty clauses.

| Checked result | Scope |
| --- | --- |
| `scheduled_count` | Every legal list of DIMACS clauses has its exact integer model count after normalization, parameter selection and finite DFS, using the verified fixed-density contraction routine at each terminal formula. The theorem takes no tree or guessed depth as input. |
| `successful_count` | For a partial leaf evaluator, a successful traversal returns the initial accumulator plus all pending model counts, provided every successful leaf result is correct. A failed leaf propagates through the accumulator. |
| `scheduled_occurrences` | Every emitted leaf of a width-`k` input satisfies the two-polarity occurrence bound. For fixed `k` the explicit bound grows as `O_k((den log(2+den))^(k-1))`. |
| `stack_space` | The pending DFS stack contains at most `R+1` formulas and at most `R*(R+1)` literal occurrences in total. |
| `candidate_space` | The selector has at most `(mass(S)+1)*2^k` distinct width/core pairs for a current formula `S`. |
| `node_counter` | The number of processed nodes plus the remaining stack potential is at most `3^R`. The potential is a proof device. The source maintains a node counter. |

The earlier `SparseTraversal.scheduled_count` uses `FixedDensityProgram.count`
at the leaves. The parity-query implementation has its own theorem below.
The bounds above account for pending formula contents and selector
cardinality. The node bound in the declared variable count appears below. Mutable-executor
refinement and full bit-time and working-space bounds remain open.

Run `python3 scripts/extract_sparse_split.py` to check the reviewed Python
selector, parameter search, child equations, and stack traversal. Run
`bash scripts/check_mode_count_lean.sh` for the proofs.

## Distance of the constructed checks and exact parity-query leaves

For a nonempty leaf with `m` clauses and positive occurrence parameter `B`,
put `μ = m.bit_length()` and `P = 20000 B² μ²`. The theorem
`TannerProgram.matrix_distance` constructs the initial matrix and proves
that every nonempty set of coordinates passing all its rows has weight
at least `ceil(m/P)`. It applies on both sides of `m = P`.

* `TannerBias.paper_shifts` derives existence from finite exponential moments
  on the Boolean cube. `TannerLocal.exists_local` counts the matrices that
  fail on a light nonzero word. `TannerSearch` shows that both first-valid
  integer searches cover those witnesses, including their shortcut cases.
* `TannerWalsh.mixing` derives the cut bound from Walsh orthogonality.
  `TannerChecks.distance` combines it with the two local parity syndromes.
  Port indices keep parallel edges distinct. `TannerLayout.mask_bit`
  identifies the retained coordinates on either side after shortening.
* `TannerProgram.exact_count` uses the resulting distance at every greedy
  round, with grouped recursive contraction supplying the numerical scores.
  `TannerReduction.scheduled_count` composes these leaves with the terminating
  sparsification traversal. For legal signed clauses, at least 20 declared
  variables and width parameter at least two, its output equals the number
  of satisfying assignments to all declared variables. The construction
  selects its own dyadic sparsification parameter, occurrence bound,
  working group size, initial matrix, and greedy candidate order.

The mathematical search ranges are finite and can be enormous. Python
checks resource limits before and during these searches and may return
`INCONCLUSIVE_RESOURCE_LIMIT`. The source gate checks the syntax of the
reviewed construction and the regression suite exercises shortening and
rejects changes to its bit operations. Full runtime refinement and whole-program complexity remain open.

`TannerDIMACS.exact_count` joins the fixed-density and arbitrary-density
branches at the parsed file. The selector uses the original clause count.
The parity route canonicalizes signed literals before finding the maximum
clause width. The unit-clause case counts free variables and returns zero
when both signs are required. `TannerUnits.exact_count` proves this by a
bijection from assignments on the free variables. A file outside the
recognized DIMACS grammar returns `none` in the mathematical interface.

## Clause changes at a split and eventual degree admission

For a normalized formula, `SparseInsertions.split_changes` identifies the
new clauses in each child after subsumption. The first child inserts the core.
The second inserts all distinct petals and the negated core units that were
absent in the parent. Every removed clause contains a strictly smaller, newly
inserted clause that survives in that child. The petals have width
`c - H.card` and number at least `M^(c - H.card)`. These statements apply
at every reachable split by `SparseInsertions.reachable_reduced`. The path accounting below uses the strict-subset witness for each deletion.

For each fixed clause width `k ≥ 2`,
`SparseReachableAdmission.reachable_preflight` gives one cutoff in the
declared variable count. Above that cutoff every nontrivial reached leaf's
modeled grouped-degree check succeeds, on every heavy-variable assignment.
The theorem quantifies over **all** candidate lists of length at most `3*n`
and over every incidence cap. At round `i < 3*n`, scoring any proposed
candidate adds one row to the `i` previous rows. This includes a candidate
whose score causes the greedy search to discard it.

The leaf-density proof bounds the number of clauses using the variable
occurrence bound. The Tanner and greedy rows then give at most `6*n`
tests, each involving only polylogarithmically many variables for fixed
width. Restricting a parity equation to a heavy assignment can only remove
variable incidences. Every remaining free variable satisfies the source
frequency threshold. The balanced blocks therefore have total row and
column loads at most `O(n^(3/4) polylog(n))`. Each indexed width
`ceil(log2(binomial(N,d)))` is at most `N`, so the degree dynamic program
also obeys that bound. Eventually it fits the source limit
`ceil(s^(9/10))`, since `s ≥ n`. The theorem establishes existence of
a cutoff and gives no measured practical crossover.

The formal admission result concerns this particular fallback to exhaustive
counting. Source extraction checks the reviewed binomial updates, maximum
recurrence and heavy threshold. A complete executable refinement and global
bit-time and space bounds remain open.

## Size of the sparsification tree

For legal normalized clauses on `n` declared variables with width at most
`k ≥ 2`, let `d = SparseTraversal.denominator n`. Every prefix of the
scheduled depth-first traversal, including a complete execution, satisfies

    (processed_nodes + 1)^d ≤ 2^(n + d).

This is the integer form of `processed_nodes ≤ 2 · 2^(n/d) − 1`.
The selector and stopping test are those of the implementation. The bound
counts node occurrences even if two formulas happen to be equal.

1. `SparseMarks.preserve` uses both selector priorities. If a step inserts
   width-`j` clauses, the parent had fewer than `M^(j−i)` width-`j`
   clauses containing a fixed nonempty size-`i` literal set for `i<j`.
   A right branch introducing petals obeys the same bound on new clauses
   containing that set. A larger shared core would have taken priority.
2. `SparseHistory.total_insertions` counts historical insertions even if a
   later normalization deletes them. A deleted mark contains a fresh
   strict subset. Covering all those deletions by the new subsets gives
   at most `4 (3M)^(j−1) n` insertions of width `j ≥ 1` on each path.
3. `SparsePathBudget.path_limits` then bounds the depth by `C n` and
   the number of right turns by `floor(Γ n / M)`. Here `C` and `Γ`
   are the sums in `SparseParameter.cost` and `SparseParameter.gamma`.
4. For a node at depth `u` with `b` right turns, put `Q = C M`,
   `D = C n`, and `R = floor(Γ n / M)`. Assign the node the quantity
   `(1 + 1/Q)^(D−u) Q^(R−b)`. It is at least one and equals the sum for
   its two children. Raising the root quantity to the power `M` and
   using `(1 + 1/Q)^Q ≤ e < 4` gives at most `(4Q)^(Γ n)`.
   For the dyadic parameter selected for `σ = num/den`, the stopping test
   yields `leaves^den ≤ 2^(num n)`.
5. `SparseTreeSize.traversal` counts one node per source stack transition.
   A completed binary traversal visits exactly `2 leaves − 1` nodes.
   `SparseTreeSize.scheduled_steps` specializes the result to `num = 1`
   and `den = d`. The theorem `SparseTreeSize.subexponential_steps` proves
   that for every fixed positive integer `q`, eventually
   `(processed_nodes + 1)^q ≤ 2^n` uniformly over these inputs.

The proof covers the number of sparsification nodes. Finding a split and
evaluating its descendants still incur computation and working storage.
