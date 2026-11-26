# Native arithmetic in recursive contraction

## What Lean checks

For a binary defining polynomial of degree $e>0$, the scalar multiplication
model reads the low $p$ bits of each input coordinate, accumulates the
convolution and visits the high coefficients in descending order. At live index
$k$, subtracting the masked top coefficient at each lower tap replaces
$U^k$ by its residue modulo the monic defining polynomial. The invariant
interprets only the currently live prefix. This accounts for the stale high
coefficients in the C++ scratch array. The proof includes skipped zero rows
and skipped zero top coefficients.

`ModeCount.NativeProduct.native_correct` covers signed input integers,
64-bit unsigned wraparound at precisions through 64, and integer arithmetic
above 64 bits. `ModeCount.NativeJet.working_product` composes scalar
multiplication with the executor's truncated convolution in $V$, coordinate
masking after addition, upward tap enumeration, and the homomorphism into the
working ring used by recursive contraction. It holds for every positive
extension degree and every jet length.

The recursive evaluator's leaf branch now enumerates integer assignment words
and visits the vertices in order. `ModeCount.NativeJet.native_leaf` interprets each integer
array produced by these loops as the direct contraction of the corresponding
tensor entries. Tensor callbacks supply the entry coordinates.
The interpolation branch performs Horner
evaluation and updates the two coefficient arrays in forward sample order.
The proof identifies these updates with Newton interpolation over the working
ring. The theorem `ModeCount.Creation.packed_recursive_contraction` uses these
branches at every depth.

## Child creation and Hermite readback

The manuscript tags each tensor with its creation precision. In the recursive
model an inherited vertex keeps its integral entry function and its original
port occurrences. Only a newly constructed packet is lifted. For each of its
two polynomial axes, `packetLift` takes the monic remainder and uses the
unique integer word in the creation residue class for every scalar coordinate.
`packetLift_section` proves exact reduction back to the packet value.
`packetLift_higher` proves equality of the actual coordinate words at every
higher precision for the nontrivial coefficient rings. This distinction matters
when a later deformation separates contributions that canceled at creation.

The packet coefficient first compares total requested degree with row count.
`rowChoices_eq` proves that this rejection and enumeration over the positive
tags compute the full affine coefficient. A zero-row packet with zero requested
degree still contributes the empty product.

At each active parent the recursive model takes the canonical words of the
Newton polynomial coefficients and combines the complete tapered jets.
`taper_fits` proves every required weight fits in the computed polynomial.
`levelLoss_closed` gives the integer formula used by the runtime.
`recoveryGuard_valid` bounds every weight's denominator loss by the maximum
over node valuation levels and `last_weight_loss` proves the final weight
attains its node's loss.

`readWord_correct` proves the low guard bits vanish and the right shift
returns the parent's unique word, even when the rational jet sum differs from
the integral parent by a nonzero multiple of the target modulus. The fold
reduces after every addition. Its one-coordinate state is always below
$2^{p+G}$ for precision $p$ and guard $G$. For the weights, `loopWeight_eq` proves that each local signed-binomial
recurrence, truncated convolution across other nodes and rolling weight computation
gives the Hermite functional on any finite rational grid. The recursive model
generates its weights this way. `array_fold_eq` proves that a fresh buffer,
row-major updates at index $i+k$, and skipping zero input rows give exactly
the same convolution at every retained order. The source gate extracts the factor recurrence,
initial Horner update, tail scale and consecutive-weight transition from Python, as well as the
accumulator update, low-bit test and shift. The recursive evaluator uses this
readback in every active call. Its list of terms specifies the sum. The
resource proof bounds the unmasked update intermediate by $2^{2(p+G)}$,
the guard by $6h2^a+4M(a+1)$, and the number of contributions per output
coordinate by $2^{a+1}4M$. Input conversion, rational weight construction,
tensor callbacks and retained memory have separate costs.

## Resource bounds and source correspondence

For degree $e$ and $c$ lower taps, one scalar product uses at most $e^2$
multiply-adds and $(e-1)c$ reduction subtractions. The C++ source allocates
two vectors of length $e$, a product vector of length $2e-1$, a tap list and
the returned Python tuple. For canonicalized inputs of magnitude at most
$B=2^p$, the uniform wide-integer bound after $n$ reduction steps is
$e^2 B^2+n c B$. Input conversion, Boost temporaries, Python object allocation,
and storage retained by an evidence consumer require separate accounting.

For a reachable active call on the prescribed large-size schedule,
`ModeCount.Creation.padded_calls_bound` bounds child requests by

$$
2^{a+1} [M(2^{a+1}-1)+1] \;64\exp(2\pi\sqrt{34}\,M/\sqrt{u}).
$$

The count includes the full padded packet inventory, zero-valued products,
each interpolation evaluation and all 64 groups. It covers both supported
first-weight choices. The proof derives the per-node precision and packet
capacity estimates from the reachable schedule. It does not price an
individual child request or prove an asymptotic bound for the binary.

The extraction gate translates the three scratch-array index expressions.
It pins the rest of the reviewed C++ translation unit. The wheel loader checks
the build-time source digest against the packaged source. The proof relies on
the specified behavior of the Python integer conversion, Boost bitwise
arithmetic and the compiler. A digest identifies a build input. It cannot
verify generated machine instructions.

Source-level qualification still requires a single correspondence proof for the
executable's tensor callbacks and ordered packet construction, its mutable
array traversals and the runtime's control flow and error handling. Source
extraction verifies selected arithmetic expressions. The interpreted Python
loops, allocation and the semantics of Python integers and Fraction operations
remain part of the executable correspondence obligation. Whole-executor bit time and peak space also require
bounds on allocation, callbacks and live state at every active frame.

## Reproduction

From the source directory, run the following with the project's pinned Lean
toolchain and a C++17 toolchain with Boost headers installed.

```sh
python3 setup.py build_ext --inplace
bash scripts/check_mode_count_lean.sh
VERITAS_RING_BACKEND=cpp PYTHONPATH=src python3 -m pytest -q tests/test_manuscript_native_ring.py tests/test_manuscript_certified_two_level.py tests/test_manuscript_executor.py
PYTHONPATH=src python3 scripts/benchmark_manuscript_ring.py --ring-reuse
VERITAS_RING_BACKEND=cpp python3 scripts/validate_manuscript_certified_two_level.py --output-dir ../two-level-evidence
```

The last command runs a one-wire, two-active-level experiment at jet length
two. Its checker multiplies the returned children for each of the two surviving
modes and reconstructs each parent using four Lagrange samples at each of two
Hermite nodes. Multiplying the recovery functional by 128 gives weights
($(64,10,1)$) at the negative node and ($(64,-10,1)$) at the positive node
on the three scaled Taylor coefficients. The checker tests divisibility by
128 before recovering the lower-precision value. A separate direct contraction
checks every recovered node. The experiment uses a scaled schedule.
