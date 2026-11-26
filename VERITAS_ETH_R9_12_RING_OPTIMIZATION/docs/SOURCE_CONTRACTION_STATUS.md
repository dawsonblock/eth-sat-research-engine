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

`ModeCount.SourceCNF.packed_count` applies the recursive tensor theorem to the clause/equality construction under its explicit component-naming and field hypotheses. `ModeCount.SourceCNF.normalize_count` and `ModeCount.SourceCNF.leaves_sum` account for declared variables and disjoint splits. A program that accepts arbitrary DIMACS still needs a proof that its parser and constructors establish those hypotheses.

## Results and remaining gates

| Source operation | Checked result | Remaining dependency for the public executable |
| --- | --- | --- |
| Child description and packet entries | Source half-edge order, inherited port reads, row-then-column packet ports, empty packets, affine choice sums, creation-precision readback and signed Cauchy arithmetic | Composition from the validated parent object, allocation of the actual child and recursive callbacks through the complete driver |
| Parent point and recovery | Retained-mode order and group products; successful point-fold values and exact local call/add/multiply counts; existing Newton and tapered-Hermite readback theorem | Combine the padded traversal, scalar primitive interpretation, field search, exceptions and resource limits into a source simulation for every depth |
| Admission | The source preflight visits upper counts obtained by repeated division by eight. It examines all eligible depths, terminates, and eventually admits the manuscript schedule for every fixed C | Relate schedule primitives, degree-root calculation and all reachable input representations to that scan |
| Rational costs | Common-denominator and magnitude bounds for partial sums and completed reciprocal convolutions; bounds for reverse Horner prefixes and the final weight denominator | Price rational normalization, all integer operations, memory management and original callbacks. Instantiate whole-run bit-time and peak-space theorems |
| SAT | Normalization and model counts, the equation for equality components and clause ports, integer recovery, declared-variable factor, density selector and disjoint split identities | Prove the parser, component validator and branch constructors produce the formal inputs; prove cost, termination and the dense parity/hash and common-zero reductions |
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
