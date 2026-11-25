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

The general model still abstracts tensor-entry evaluation, child creation-time
representatives, and the execution of Python control flow. Qualifying the
executable requires a common interpretation of those operations all the way
through Hermite decoding. A whole-executor bit-time and working-space proof
also needs bounds on runtime and allocator costs at every active frame.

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
