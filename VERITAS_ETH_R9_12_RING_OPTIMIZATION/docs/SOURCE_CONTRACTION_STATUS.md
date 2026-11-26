# Source verification of contraction and model counting

The starting theorem is `ModeCount.Creation.packed_recursive_contraction` at Git revision `394169b6fc`. The production tensor entry point is `veritas.research.manuscript.executor.contract`. Its default uses the full padded mode domain, the manuscript schedule, and first weight one. The public DIMACS entry point for the combined algorithm is now:

```sh
PYTHONPATH=src python3 -m veritas.research.manuscript.cli count-manuscript --dimacs input.cnf
```

The combined route handles the bounded range first, then selects the clause network when the original clause count is at most the declared number of variables times the ceiling of the binary logarithm of the ceiling of its binary logarithm. At higher density it runs the parity-query route. The separate `count`, `count-optimized`, `count-fixed-density` and experimental commands retain their own policies. The fixed-density command accepts `--max-density D` to check the promised bound before normalization.

## Input and trust assumptions

The tensor theorem in `thm:tensor-contraction` fixes constants C, A and b, with s at least 2, at most Cs wire occurrences, polynomially many vertices, maximum degree at most the ceiling of s to the power 9/10 and precision and truncation length between 1 and Cs. L is the length of the network and tensor descriptions. The allowed entry procedures are deterministic and have uniform time at most (s+L)^b times 2^(A s^(9/10)) and space at most (s+L)^b. Each Boolean wire has its own identity even when endpoints coincide. An isolated vertex contributes its scalar entry.

The array table readers use little-endian port positions. Higher precision reads retain the coefficient words computed at creation. An `OriginalTensor` additionally needs a pure, total evaluator on valid bits and a proof of its cost. Its bytes and callable type alone do not supply those facts. The source analysis uses standard integer, rational, collection and exception semantics. It trusts the source translators, interpreter, native runtime and compiler where specified. Fixed-machine addressability and an event consumer's retained history require separate resource accounting.

## What the new theorems establish

`ModeCount.SourceChild.assembled_child_contract` evaluates a child with dense wire IDs and ordered row, column and packet port lists. It accounts for parallel wires and zero-port packets. For a validated layout and a ring satisfying the stated precision hypotheses, `ModeCount.SourceChild.assembled_point` proves that summing these child contributions over the prescribed modes gives the original deformed point evaluation. Its hypotheses do not assume equality of individual child answers. `ModeCount.SourceEntry.packetWord_eq` connects the callback's Cartesian coefficient computation to its creation-precision word. `ModeCount.SourceEntry.denominatorWord_eq` establishes the signed Cauchy denominator after removing powers of two and inverting its odd part.

`ModeCount.SourceCost.execution_calls` bounds the number of calls in a completed tree whose child inputs obey the proved wire, group and precision invariants. For sufficiently large λ with 2^(λ−1) ≤ s ≤ 2^λ and a reachable root of bounded size, its bound is exp((2^11 · 2π√34 · C + 1)s/√λ). The proof enumerates signed nodes, Newton points, retained tuples and groups, including repeated requests, then sums through the actual stopping depth. Assigning a bit cost and a live-space bound to each such visit remains open.

### Hermite weight computation inside a recursive call

At one node let `v[k]` be the reciprocal-series coefficients, `q` the multiplicity, `E` the outer factor evaluated at zero, and `x = -t/α`. The source computes each required weight in order from

```text
W[0]   = E * Horner(x, v[0:q])
W[j+1] = x * W[j] - (E * x^q) * v[q-1-j].
```

The exponent of the discarded term is always `q`. The source computes its scale once whenever a second weight is required. `rollingWeight_eq` proves equality with a separate Horner evaluation of the defining prefix for every retained order. `computedWeight_eq` connects the resulting sequence to the tapered grid functional. The source extractor checks the loop structure and translates its rational update expressions. The arithmetic interpretation assumes exact Python `Fraction` semantics.

For a full jet the final loop stage takes `2q − 1` iterations, previously `q(q+1)/2`. The first `q` iterations perform Horner updates and the next `q − 1` advance the weight. For example, at `M=24, a=3, u=2, t=7`, the 72 exact weights agreed with revision `96970eb42c`. Final-stage iterations fell from 2,628 to 143. Including reciprocal construction, the same routine used 27,276 work units, down from 29,761. Exponentiation and large-integer operations have separate costs.

For a completed modeled padded traversal, let `H` count just those final-stage iterations over all visits, and `N` count all contraction calls, including the root. The zero exponent tuple exists at each sampled point and generates 64 group calls. Since every active multiplicity fits the sample grid, `32H + 1 ≤ N`. The tree sum counts repeated child requests individually. The scheduled call theorem then bounds this component across recursion.

While a parent waits for a child it holds at most one completed weight tuple. Recovery releases the previous node’s polynomial and tuple before proceeding to the next node. Each active tuple has at most `4M` rational slots. If the root has `M₀` wires, the wire decrease bounds the sum of these tuple lengths on a suspended branch by `128M₀/29`. Ring construction also checks the configured bit-width and item allowances before allocating the precision mask or jet vectors. The slot bound counts tuple entries. The underlying rationals and the interpreter need additional space.

At Newton sample index `i`, each suspended parent holds `i` polynomial jets and `i+1` scalar basis coefficients. With extension degree `e`, jet length `ell` and child precision `p`, their fixed-width coordinate payload is `(i*ell + i+1)*e*p` bits. `suspended_newton_bits` derives a polynomial bound on the sum of those bits through a reachable call stack under the root jet-length and scale bounds. It uses the index from the request, the precision passed to that child and the wire decrease for its group. The bound covers the two interpolation arrays at child callbacks. Transient arrays during an update, reciprocal scratch, and the process heap have separate costs.

If the reduced denominators of the input coefficients divide `D` and their magnitudes are at most `B`, each normalized output denominator divides `den(E) D den(x)^q` and its magnitude is at most `|E| B (1+|x|)^q`. Both multiplication results feeding a transition have reduced denominators dividing `den(E) D den(x)^(q+1)`. The array-storage theorem derives the denominator and magnitude inputs from the actual sequence of reciprocal factors, starting from the unit series. Converting these estimates to a whole-program bit-time and heap bound still requires pricing normalization and the other contraction phases.

## From DIMACS text to an integer

`ModeCount.FixedDensityProgram.exact_count` applies to every file accepted by the formal DIMACS grammar. A supplied density limit checks the original clause count. On acceptance the result is the number of Boolean assignments to all declared variables satisfying the input clauses. The theorem has no caller-supplied component bijection, child answer, field polynomial or ordering hypothesis. It includes the two immediate answers, exhaustive counting at the degree exception, and the ordered recursive root at the source size, coefficient precision and default mode weight. The root itself dispatches between direct contraction and the active schedule.

The text model uses signed decimal tokens, comment lines, a single header and zero-terminated clauses that may cross lines. `DIMACSText.read_iff` characterizes the lexer and body parser together. `CNFPositions` identifies each literal occurrence by its clause and port index. `CNFChain.names` derives the equality components by following consecutive links in each variable chain. `CNFOrdered` emits the internal links first, then the clause occurrences, and supplies the resulting half-wire numbers and ordered bits to the clause and equality predicates. The numerical readback recovers the constant coefficient modulo 2^(n+1) and restores the unused-variable factor. This precision also recovers the all-satisfying answer 2^n.

The equality-junction arity is exactly the smaller of three and the variable's occurrence count. Subdivision columns have degree two. The degree exception therefore restricts exhaustive fallback to sizes satisfying `s^9 < max(3,k)^10` for clause width `k`. The encoding has at most `4*k*m` wires for `m` normalized clauses. The execution-tree bound controls the number of visits under the stated tree relation. It leaves the cost of each visit and the storage simultaneously live during that visit to be proved.

The theorem is about a total Lean model. The Python source gate extracts the two equality-chain address calculations and fingerprints the reviewed callers. Translating the remaining control flow, mutable dictionaries, union-find, resource exceptions, native arithmetic and field search requires separate refinement proofs. The field existence proof constructs a mathematical witness through a finite field and a primitive element. The ordered contraction result also permits any supplied modulus satisfying the field requirements. Python accepts some extra integer and whitespace spellings outside the documented text grammar. The independent kernel export checks proof terms.

## From the stored packet to the recursive call

For wire occurrence `e`, packet ordinal `k` and slot number `s`, `ModeCount.PacketOrdinal.records_exact` proves

```text
(s, e) belongs to returned_packet[k].slots  ↔  packet(e) = k and slot(e) = s.
```

Its input is the parent's occurrence table, vertex label order and active coordinate. The record model visits directed classes in first-occurrence order, numbers each occurrence within its class, appends the encoded pair and sorts the stored tuples lexicographically. The proof derives membership, wire uniqueness and order through those operations. It covers repeated endpoints and empty padded keys. `PacketSlots.cauchy_difference` proves that two stored slot numbers yield exactly the integer difference used by the kernel. The Lean plan constructor `Creation.compilePacked` now reads the numeric slot from these records at every depth. Its existing well-founded recursion and Hermite recovery use that slot.

`NetworkEdges.validated_ends` derives both endpoint lookups from the validator's per-side uniqueness and total of twice the wire count. `ReturnedNetwork.Parent.point_on_parent` uses the parent vertex tuple and its ordered port lists to construct the inherited group and port maps. The sequential point fold executes 64 child calls and 64 multiplications per retained tuple, including calls after a zero factor.

`ReturnedChildRun.invoke` constructs a dense child network, retains the integral inherited entry function, freezes the new packet entry at its creation precision and calls the well-founded solver at the next depth. `complete_point` proves that these calls finish in the total Lean model and return the exact deformed point. This discharges the child-value premise of the earlier point theorem.

`ReturnedHermite.recovered_parent` starts with ordered vertex and port tuples and supplied tensor entries. At every active Hermite node it samples the recursive point on the finite-extension grid, obtains the full normalized polynomial by Newton interpolation, reads the tapered coefficients with the integer guard, and reassembles the parent ring element. Its conclusion is the original Boolean wire sum reduced to the requested precision. It permits parallel wires, isolated vertices, arbitrary port interactions, positive jet length, and both admissible first weights. It requires valid endpoint data, the field and grid-capacity hypotheses, and the active parameter inequalities. Descendants use the typed well-founded solver. Correspondence between all Python operations and this model remains an executable refinement obligation.

`OrderedRoot.contract` uses the root wire bound, the preflight decision, the leaf threshold, and the manuscript schedule at depth zero. The direct branch enumerates little-endian assignments and reads vertices in input order. On admission, the proof obtains the active precision-level and grid-capacity inequalities from the preflight checks. The recursion uses the prescribed packed policy on descendants with the supplied valid numberings. `OrderedRoot.contract_correct` states the resulting equality for both branches after field selection. Its assumptions include the defining polynomial's degree and irreducibility, positive precisions and jet length, and total tensor entry functions.

The packet inventory contains exactly one occupied record per input wire. For packet width exponent `a` and wire count `m`, fixed-width storage for the two integer fields of all occupied records is `m * (a + floor(log2(m)) + 1)` bits for positive `m`, and zero bits for `m = 0`. Along a depth-first call path the total number of occupied records is at most 32/29 times the root wire count. This follows from the constructed child inequality `32 * child_wires ≤ 3 * parent_wires`. Python object headers, padded keys, dictionary state, sorting workspace and tensor coefficients need their own space bounds.

## Results and remaining gates

| Source operation | Checked result | Remaining dependency for the public executable |
| --- | --- | --- |
| Child description and packet entries | Source half-edge order, inherited port reads, row-then-column packet ports, empty packets, affine choice sums, creation-precision readback and signed Cauchy arithmetic | Connect Python allocation, dictionary access and callback evaluation to the checked dense child input and its frozen entries |
| Parent point and recovery | Ordered retained modes, total typed child calls, exact group products and loop counts, Newton coefficients, and tapered Hermite reconstruction of the original parent sum | Combine the padded traversal, scalar primitive interpretation, field search, exceptions and resource limits into a source simulation for every depth |
| Admission | The source preflight visits upper counts obtained by repeated division by eight. It examines all eligible depths, terminates, and eventually admits the manuscript schedule for every fixed C | Relate schedule primitives, degree-root calculation and all reachable input representations to that scan |
| Rational costs | Common-denominator and magnitude bounds for partial sums and completed reciprocal convolutions; bounds for reverse Horner prefixes and the final weight denominator | Price rational normalization, all integer operations, memory management and original callbacks. Instantiate whole-run bit-time and peak-space theorems |
| SAT | File-to-integer correctness of the modeled fixed-density route, equality-chain components, ordered port semantics and declared-variable recovery | Full runtime refinement, arbitrary-density parity/hash and common-zero reductions, and a bit-time and live-space bound for the executable |
| Binary and release | Build wheel from pinned source, replay independent certificates, export the theorem inventory and recheck its dependencies | The binary inherits source-level conclusions only under the documented runtime, ABI and compiler assumptions |

A budget refusal returns an inconclusive result. Only the normal counting path with sufficient resources and controlled output storage is a candidate for the manuscript time/space theorem. Finite scaled recursion, a successful large matching replay and measured resource consumption provide distinct checks.

## Reproduction

Use the pinned Lean toolchain, `leanexport`, `lean4lean`, Python 3.12 and Boost headers. From the project root containing `scripts/` and `proofs_mathlib/`, run

```sh
bash scripts/check_mode_count_lean.sh
python3 scripts/export_contraction_proofs.py --output-dir /tmp/veritas-proof-export
python3 setup.py build_ext --inplace
export LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean"
export PATH="$(dirname "$LEAN_BIN"):$PATH"
PYTHONPATH=src python3 -m pytest -o addopts='' -q
VERITAS_RING_BACKEND=cpp PYTHONPATH=src python3 scripts/validate_manuscript_certified_two_level.py --output-dir /tmp/veritas-two-level
```

The solver comparison runs one process per input and solver and reports peak RSS and elapsed time including startup. Supply the sharpSAT executable and the Z3 executable built for the host. Each trial receives the same external wall limit. VERITAS also retains its ordinary work budget. A disagreement makes the comparison command exit nonzero and preserves the observed counts in the JSON.

```sh
python3 scripts/compare_manuscript_cnf.py --sharp-sat /path/to/sharpSAT --z3 /path/to/z3 --seconds 10
```
