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

`TannerDistance.shortened` derives the required threshold for shortened codewords from local-code loads and a cut mixing inequality on an occurrence-indexed multigraph. Applying it to the sourced constructor still requires proving its local-code enumeration, Walsh mixing bound, and shortening correspondence. The general sparse polynomial query construction and the sparsification cost also require verification.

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
score. The remaining initial-distance premise follows from a single violation
when the number of clauses is at most the candidate length.
`SparseGreedyCount.signed_count` applies that case to signed clauses over all
declared variables. The result holds for any complete candidate order.

Run `PYTHONPATH=src python3 scripts/check_sparse_kernels.py` after the Lean
build to compare the executable Lean division and subset decoders with Python.
The source gate extracts the root suffix scan, inner jet-loop bound, and
binary subset width. The sparse theorems concern the full incidence sum.
Equivalence to the grouped, degree-capped tensor networks, completeness of
the general sparse-check construction, and whole-executor resource bounds
remain open.
