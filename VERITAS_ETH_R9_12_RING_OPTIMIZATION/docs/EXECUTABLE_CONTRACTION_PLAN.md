# From recursive correctness to executable complexity

The starting revision is `ab016a0dc2`. The target is an exact, depth-first contraction of every admissible network with the time and space bounds in `paper/quantitative-reduction.tex`. The manuscript assumes pure original tensor entries, a polynomial bound on the number of vertices, and uniform time and space bounds on the entry procedures. A theorem about completed Python returns must also specify the operational limits and the behavior of any event consumer.

| Step | Acceptance condition | Result in this revision |
| --- | --- | --- |
| Propagate the schedule | Derive the entering wire, precision, depth and degree conditions from root bounds on every generated child | `reachable_bounds`, `path_degree`, `path_activates`, `preflight_range` |
| Fix the policy | Specify which calls use direct summation and which use recursion, with the manuscript parameters | `prescribed_contraction` instantiates the policy. The large-input admission theorem supplies a single threshold depending only on the root constant |
| Bound branching | Count every Hermite node, interpolation point, retained tuple and group at a call with a uniform threshold | `reachable_child_calls` for the constructed Lean domain |
| Account for tensor entries | Relate positive target support to the full coefficient and count the choices visited, including rejected histograms | `positive_tag_coefficient` and `packet_choice_count`. Ring operation costs and the Python tuple-to-tag correspondence still need refinement |
| Control storage and arithmetic | Bound precisions on every path and the allocation of every live frame | `reachable_precision_space` and fixed-width output accumulators. The complete frame and heap bound remains open |
| Connect the executable | Check source operations against the mathematical definitions | The gate parses four live Python kernels. Lean checks their values and a bit-cost model. The remaining tensor, iterator, packing, recovery and control-flow operations require correspondence proofs |

## What the schedule proof establishes

`Reachable` records the root and the continuation's wire type, precision and depth. Its child case allows every entry table on that type. `SourcePath` additionally fixes both endpoint maps to those used by `constructChild`. The occurrence-indexed degree arguments apply to this entire class. Parallel wires remain distinct. In particular, a new packet vertex has at most two ports per packet slot. Thus the predicate includes the children of every point and tuple even when their entries differ.

For a root size bound C s, a call at depth d has M·8^d ≤ C s. Its precision is at most C s [1+d(40+8λ)] 2^a_prev. Both conclusions hold at the final leaf. Above the leaf threshold, the former bound controls d and the latter supplies the missing input to the local mode estimate. The constructor's degree cap is the least integer whose tenth power is at least s^9. The proof establishes 32768 a ≤ λ, enough slack for its two packing checks and its grid capacity. It also covers the stronger Python preflight that uses H+1 for packing at each possible depth and floor(C s/8^d) for grid capacity. The threshold is existential.

The arity theorem counts at most

    2^(a+1) · [M (2^(a+1)−1)+1] · 64 · exp(128 π √34 M/√u)

child requests per active call. The first factor bounds the complete signed node grid. The bracket is the length of the constructed Newton grid. The last two factors count the actual retained vectors and groups. `geometric_child_calls` bounds the same quantity by a polynomial prefactor 2^(8λ) times an exponential whose exponent decays as (√2/8)^d.

The count describes an evaluation that samples each point once and shares its jets between output coordinates. The abstract Lean expression uses noncomputable finite sums. The Python default domain can include extra padded, zero-contribution tags.

## Source correspondence and bounded recovery

The running `Schedule.at` and `hermite_nodes` import the four functions in `schedule_arithmetic.py`. The proof gate parses that file and compares its translated expressions with the ones imported by Lean. It rejects unsupported operations and drift. The proofs assume ordinary natural Python integers, unmodified built-ins, and a positive divisor for height. The right-shift semantics handle arbitrary depth. Lean also checks the cutoff in the sum defining a. The Python parser, translator, and interpretation of the small supported language are part of the trust boundary.

`NaturalKernel.Expr.kernel_cost` gives a work bound of 8 N (W+1)^2 and a live-operand bound of 8 (W+1) for an expression with N nodes and recursively computed width W in the stated schoolbook model. These bounds apply to the translated arithmetic. CPython allocation, object headers, dispatch, and the rest of the executor require separate accounting.

Python reconstruction now stores each output coordinate as a residue modulo 2^(p+G), where G is the maximum proved loss on the active grid. For a weight with denominator 2^j d and odd d, it accumulates its numerator multiplied by the modular inverse of d and by 2^(G−j). A nonzero low G-bit part signals a reconstruction outside the two-integral ring. Shifting the final residue recovers the target modulo 2^p. There are exactly eℓ stored coordinate residues. Their payload is at most eℓ(p+G) bits, apart from container overhead. Exact rational Hermite weights are still constructed. Their temporaries require their own bound.

## Cost derivation and remaining premises

The factors in the arity bound have different roles. For fixed C, the node, grid and group factors are polynomial in s. On a path, the existing theorem `depth_exponent` bounds M/√u by 2¹⁰ C s (√2/8)^d / √λ. Summing that geometric factor over depths gives at most twice its initial value. If the execution trace charges exactly those requests, multiplying the level bounds gives exp(O_C(s/√λ) + O_C(λ log λ)) calls. The second term comes from the polynomial overhead across O_C(log λ) depths. The trace correspondence matters because re-evaluating a subtree for each scalar coordinate changes the branching.

The default Python iterator can emit padded modes with an empty source. For its own numbering, each weight has at most P·2^(i+1) channels for P padded packets. Packing gives P·2^a ≤ 3M, so this number is at most 6M/D. The older `paper_tuple_count` theorem applies to a duplicate-free list of such channels given its packing and precision premises. A separate proof must connect that list and the carry/reset iterator to its sequence of emitted tuples. Merely reusing the occupied-tile bound for Python would skip this distinction.

For one packet entry, the producer tests the sum of nonzero target powers against the row count first. With r rows and k positive target tags, every surviving entry has k ≤ r ≤ L. The Cartesian loop therefore examines at most (L+1)^L candidates, including histogram mismatches. Each candidate stores r choices and k counters. The affine table has at most r(k+1) extension scalars. This explains which factor enters a per-entry time bound and why storing all candidates would lose the space argument. The Lean proof includes the equality of the positive-tag coefficient and the full coefficient. The theorem `scheduled_packet_width` gives L^1000 ≤ s. The theorem `entry_choice_bound` absorbs the resulting number of Cartesian candidates into exp(s/√λ). It counts candidates before charging their individual operations.

For the new modular accumulator, products of two masked q-bit factors need at most 2q bits, and a single addition costs at most one further bit before masking. `ScaledAccumulator.decode_at_target` proves that the shifted value equals the residue of the rational sum at precision p. The accumulator proof handles mixing different denominator losses and covers signed weights and exact cancellation. It does not bound the work of initially computing the weight numerator, its odd denominator, or the modular inverse.

## Completing the whole-executor theorem

1. Give the Python weighted iterator a transition relation over its actual padded channel numbering. Prove initial state, successor, exhaustion and the effect of omitting empty source tiles. Relate its complete sum to `networkSampleWith`; also bound the work of each carry/reset and immutable tuple copy.
2. Prove the deterministic packing labeler, slot encoder, creation-time lifts, extension-polynomial operations and packet entry queries refine the inputs to `compileRequest`. Prove that the signed integer coordinate for each Python node is the signed Lean grid point. Include Newton basis order, modular inversion and the rational weight generator in this refinement.
3. Instrument a single source-level transition model for the recursive call stack. A trace must count each computed Newton point once. Derive the trace's `CallTree.Branch` from `reachable_child_calls` and the iterator correspondence, then apply `contraction_calls_bound`. A policy refusal is a distinct terminal state.
4. Bound live word lengths and allocations for every operation in that trace. Count shared tensor descriptions once, include temporaries in exact rational arithmetic, and bound original entry queries by the manuscript's input hypothesis. For the normal depth-first execution, account for one unfinished sum and product per live call. Specify a bounded streaming event sink or exclude client storage explicitly.
5. Compose the operational refinement and resource bounds, freeze the source, and replay the complete theorem export. The end condition is a single result about the normal executable entry point, including the bit-work and peak-space bounds. Practical speed on DIMACS workloads is a separate measured outcome.

## Replay

From the project directory run `bash scripts/check_mode_count_lean.sh`. The gate verifies the source translation, builds the entire Lean proof project and audits its named theorem dependencies. Run `PYTHONPATH=src python3 -m pytest tests/test_manuscript*.py tests/test_openai_paper_conformance.py` for the manuscript and pinned-source regressions. The release archive includes the exported proof dependencies and the independent checker receipt.
