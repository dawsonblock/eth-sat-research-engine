# Packet entries and recursive contraction cost

## Coefficients at a packet's creation precision

An entry sums products of affine row factors in the creation ring. Digit zero
selects the constant coefficient. Each other digit selects one distinct
targeted mode, including when two modes have the same exponent. For a packet
with `r` rows and requested powers β, there are `r − sum(β)` constant digits.
A negative count makes the coefficient zero.

`PacketTensor.entry` streams the distinct permutations of this multiset.
The initial sorted word is the least admissible assignment. In each word,
the maximal descending suffix is already the largest permutation of its own
digits. To increase the word as little as possible, keep the prefix up to the
preceding pivot, replace that pivot with the smallest larger suffix digit,
and arrange the remaining digits in ascending order. Swapping with the
rightmost such digit preserves the descending order of the suffix. Reversing
it produces the required ascending order. If there is no pivot, the word is
the largest admissible assignment. These steps cover the entire histogram in
order, once per word. The empty word is emitted once.

The number of visits is exactly `r! / prod(count!)`, with the constant count
included. A successor uses O(r) digit comparisons and moves, and the iterator
uses O(r + number of tags) slots, including the current output. Each word
triggers one policy tick and one row product. Index widths and scalar
arithmetic must also be charged in a bit-cost model.

`HistogramWords.lean` proves the histogram cardinality independently by
computing a coefficient of a power of a sum of indeterminates. It also proves
that the sum over full histograms equals the packet coefficient for arbitrary
row entries in a commutative semiring. The previous Cartesian sum remains a
valid specification. The extractor lowers the reviewed Python loop guards,
signed start
indices, swap operands, and reversal interval to Lean. It checks the control
flow and the tuple snapshot against the production implementation.

In `HistogramIterator.lean`, `indexedNext_eq` proves that both index
scans, the simultaneous exchange, and the inward-moving reversal implement
the immediate lexicographic successor. The termination measure counts later
permutations. It appears only in the proof. The source starts with sorted
digits and emits a single empty word when there are zero rows and zero
requested degree. A degree above the row count yields an empty trace.

For any admissible request, `trace_multinomial` identifies the length of the
source trace with its multinomial count. `affine_coefficient` identifies the
sum of the emitted row products with the requested coefficient of the product
of the affine rows over any commutative semiring. This identity also covers
infeasible requests and additive cancellations.

For `r` rows and `N` emitted words, the iterator and row-product loop use
at most `(5r+2)N` counted operations. The count includes digit comparisons,
pair exchanges, tuple slots copied, scalar multiplications and scalar
additions. `scheduled_packet_work` places this count under the scheduled
exponential allowance. During handoff the mutable word, the previous tuple
and the new tuple together occupy at most `3r` digit slots.

`HistogramProductCost.lean` follows the actual order of scalar operands
through the row product. In the native register cost model the entire
row-product and accumulation loop costs at most
`N × (r × scalarBound(p,e) + addCharge(p,e))` for coefficient precision
`p` and extension degree `e`. For positive targeted powers whose sum fits the rows,
`affine_table_payload` bounds the affine table by `e × r × (r+1) × p`
coefficient payload bits.
The source-factor and affine-table arithmetic now have the composed bounds below.

## Execution covered by the preparation proof

Use the manuscript `contract` entry point with its ordinary mode domain, the
source schedule, the C++ scalar multiplier, and `event_sink=None`. The
totality target uses `Limits(max_work=None, max_seconds=None, max_items=None,
max_integer_bits=None)`. Finite allowances can return an inconclusive result.
The proof permits the original and stronger mode weights at legal crossings.
The optional experimental packet kernel and its caches have a different
allocation model.

A root supplies finite ordered ports with identified wires, a fixed size
constant, degree and dimension bounds checked by `contract`, and canonical
base-ring entries at creation precision. For `OriginalTensor`, exactness
and termination of the user-supplied callback, its working space and its
entry-time bound are input contracts. The asymptotic target allows polynomial
space and a polynomial description factor times exp(O(s^0.9)) entry work.
Dense tables and clause and equality tensors use the built-in entry paths.
The intended theorem uses a bit-cost machine with scalable indices. The ABI
of an installed CPython binary imposes fixed object and index size limits.

## Packet arithmetic at creation precision

`PacketPreparationGeometry.creation_entry` constructs the histogram trace
for the selected mode lists. Its returned scalar equals the requested
coefficient of the product of affine rows times the product of the source
moments. The Cauchy numerator uses every retained signed-grid root. The
odd denominator word comes from the signed factorial derivative. The proof
covers repeated port occurrences, empty lists, and the two early returns.
`target_slot_bit` derives the crossing bit for a row and target tile of a
directed packet. `computed_weight` proves divisibility of the computed mode
by the stronger power of two at these crossings.

The crossing denominator is one modulo two in the extension ring. With
initial inverse one, each Newton update squares the residual. Exactly
`(p-1).bit_length()` rounds suffice in characteristic dividing 2^p,
including zero rounds at precision one. In the source moment, square and
multiply masks each product at creation precision. The masked power equals
ordinary modular exponentiation. Its unreduced product uses at most 2p bits.

`PreparationCost.work_bound` adds the packet mode-index scan, integer source
moments, Cauchy evaluation, source powers, table signs, histogram digit
traversal, native product loop, and final scalar multiplication in the stated
register model. It charges the scan on an infeasible target and all sourced
moments before the zero-source exit. With N emitted words the bound is
`fixedWork + N × perWord`. The latter includes r scalar products, a scalar
addition, and a digit-operation allowance per word. `scheduled_work` applies
the packet-width theorem to N. The combined theorem
`PreparedEntry.coefficient_and_work` uses the same generated histogram,
source-zero decision, and row table for both the value and its work ledger. `scanned_digit` proves that the active packet lookup
lands inside the emitted exponent vector and that its digit and exponent each
fit the creation-precision bit length. The index and elementary integer-operation
prices are explicit inputs. `feasible_build_peak` bounds the accumulating
table, including a partially filled row, by e r(r+1)p bits plus scalar scratch.
`derivative_width` bounds the magnitude of the unreduced kernel denominator.

The runtime-to-Lean boundary includes the reviewed AST extractors, the choice
of mode lists, interpretation of the scalar register representation, and the
external integer and allocation semantics. Whole-entry bit pricing still has
to cover kernel initialization (factorials and the modular odd inverse), slot
and valuation guards, conversion and embedding, allocation, and budget
bookkeeping. Peak space for the interpreter and native conversion buffers
also remains open. The whole-program execution and cost premises and the
fixed-density counting corollary still require refinement.

## Bit widths and time

`GridWeightSize.lean` bounds the reduced denominator of each rolling weight
on an integer grid by divisibility into

```text
alpha^q × product over other nodes s of abs(t-s)^(multiplicity(s)+q-1).
```

The proof covers the reciprocal convolution seeded at one, the outer factor
and the rolling recovery recurrence. `ScheduledWeightWidth.lean` specializes
the numerator and denominator bounds to the positive-multiplicity signed
node schedule. With width L = 2^a and M wires, each reduced integer fits in
O((a+1) M L) bits, allowing a leading bit. A cost model for the integer
products, divisions, GCDs and allocations performed inside rational arithmetic
is still needed.

`ChildRequestCharge.lean` represents each call occurrence with its own local
work and a list of child receipts. If the local cost is bounded by
P times (1 + children + E for a leaf), the total is at most
P times (2N − 1 + E times the number of leaves). Repeated requests for the
same input count separately. The scheduled theorem combines this identity
with the existing call bound and the direct-leaf assignment bound. Its
local-cost premise is an obligation for the executable. A policy work unit
does not supply a bit-operation certificate.

## Grouped sparse networks

`GroupedWireBudget.lean` bounds the sum of the actual binary index widths.
The additive rounding term is one per block. For nonnegative degree counts
with sum at most K and total incidences at most K × 2^e, the wire count is at
most the number of blocks plus (e+2)K. The proof bounds the product of the
binomial coefficients before charging any rounding.

`SparseFamilyScale.lean` applies this to the grouped constructor with at most
cn equations, at most λ^c monomials per equation, maximum monomial degree k,
n ≥ 20, ν ≥ 2 and λ ≤ 2^ν. It derives the uniform constant
1 + 2k(c+2)(c+1) for every retained degree array, including the executable's
precision and jet-length requirements. Establishing those hypotheses and the
cost of entry evaluation throughout the general CNF driver remains a
separate obligation.

Process-wide binomial memoization has been removed. Rank and unrank still
use exact binomial coefficients. Working-space qualification also needs a
bound on all simultaneously live interpreter objects, the original entry
procedures, and any consumer of streamed events.

## Reproduction

Run from the project directory with its pinned Lean toolchain and Python
test dependencies.

```sh
python3 scripts/extract_entry.py
python3 scripts/extract_histogram_step.py
python3 scripts/extract_packet_preparation.py
python3 scripts/extract_grouped_formulas.py
PYTHONPATH=src python3 -m pytest -q tests/test_manuscript_packet_preparation.py tests/test_histogram_step_extraction.py tests/test_manuscript_histogram_words.py tests/test_manuscript_source_children.py tests/test_grouped_formula_extraction.py
bash scripts/check_mode_count_lean.sh
python3 scripts/export_contraction_proofs.py --output-dir /tmp/veritas-independent-proof-export
```

The export command expects a fresh output directory. The numerical regression
evaluates the 32-row, one-target packet directly as a rational Cauchy product
and checks the canonical lift from its creation precision.
