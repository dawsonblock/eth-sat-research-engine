# From recursive correctness to executable complexity

The starting revision is `ab016a0dc2`. The target is an exact, depth-first contraction of every admissible network with the time and space bounds in `paper/quantitative-reduction.tex`. The manuscript assumes pure original tensor entries, a polynomial bound on the number of vertices, and uniform time and space bounds on the entry procedures. A theorem about completed Python returns must also specify the operational limits and the behavior of any event consumer.

| Step | Acceptance condition | Result in this revision |
| --- | --- | --- |
| Propagate the schedule | Derive the entering wire, precision, depth and degree conditions from root bounds on every generated child | `reachable_bounds`, `path_degree`, `path_activates`, `preflight_range` |
| Fix the policy | Specify which calls use direct summation and which use recursion, with the manuscript parameters | `prescribed_contraction` instantiates the policy. The large-input admission theorem supplies a single threshold depending only on the root constant |
| Bound branching | Count every Hermite node, interpolation point, retained tuple and group at a call with a uniform threshold | `reachable_child_calls` for the constructed Lean domain |
| Account for tensor entries | Relate positive target support to the full coefficient and count the choices visited, including rejected histograms | `positive_tag_coefficient` and `packet_choice_count`. The directed stream proof below now identifies each exponent with its packet tag. Ring operation costs remain open |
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

The default Python iterator includes all residues of each active packet at each retained exponent. Its actual flat weight is `first + index // channels`. Here `channels` is the number of packets with unequal labels at the selected coordinate times 2^(i+1). `weight_count` bounds the multiplicity using the remainder of the flat index. With zero channels the generator emits exactly the empty vector. `scheduled_vectors` bounds this complete list by exp(2π√34 M/√u) under the stated reachable schedule and packet-count conditions. Empty source tiles count toward the bound.

For one packet entry, the producer tests the sum of nonzero target powers against the row count first. With r rows and k positive target tags, every surviving entry has k ≤ r ≤ L. The Cartesian loop therefore examines at most (L+1)^L candidates, including histogram mismatches. Each candidate stores r choices and k counters. The affine table has at most r(k+1) extension scalars. This explains which factor enters a per-entry time bound and why storing all candidates would lose the space argument. The Lean proof includes the equality of the positive-tag coefficient and the full coefficient. The theorem `scheduled_packet_width` gives L^1000 ≤ s. The theorem `entry_choice_bound` absorbs the resulting number of Cartesian candidates into exp(s/√λ). It counts candidates before charging their individual operations.

For the new modular accumulator, products of two masked q-bit factors need at most 2q bits, and a single addition costs at most one further bit before masking. `ScaledAccumulator.decode_at_target` proves that the shifted value equals the residue of the rational sum at precision p. The accumulator proof handles mixing different denominator losses and covers signed weights and exact cancellation. It does not bound the work of initially computing the weight numerator, its odd denominator, or the modular inverse.

## Directed padding and the executable iterator

For any fixed signed sampling node, `DirectedLayout.Layout.stream_contraction` identifies the direct Cauchy contraction with a sum over generator positions. Each summand contracts one constructed child for every group. `ordered_point` gives the same equality for the two left folds in the checked `point_contraction` loop. It treats ring operations and exact child contractions as the primitives of that loop. The theorem works over any commutative coefficient ring where 2^p vanishes. It assumes the slots are in range, the row and column labels follow the two packet orientations, and the first weight satisfies 0 < w ≤ a+1−i. The signed node has the form 2^i(2j+1). The proof instantiates the geometric expansion, including padded directions with no column. `ordered_refines_network_sample` identifies the directed result with the occupied-tile sample used in the all-depth proof for the same layout and coefficient ring.

`PythonOdometer.stream` establishes the yield sequence and final exit of the right-to-left loop for positive weights and precision. The running weight equals the weighted digit sum at every suspension. `vector_at_position` identifies every coordinate of each emitted vector with its dependent packet exponent. `packet_index` checks the reverse index used when reading a packet's exponents. These statements give an equality for each contribution as well as equality of the final sum. `empty_source_product` derives zero for the entire child product when a positive exponent selects an empty source fiber. The proof allows a zero exponent on the same fiber.

For K coordinates and N yields, the total number of iterator budget ticks plus immutable tuple reference copies is at most N(2K+1), including the final carry. The digit payload of two vectors is at most 2K times the binary width of p. Python shares integer references between the mutable list and the current tuple. The bound permits two copies. Object headers, counters, pointers, caller-retained tuples and arithmetic temporaries require separate accounting. `scheduled_vectors` controls N before pruning any zero contributions.

The source gate checks the complete control shape of `Domain.tuples`, the default domain constructor, the packet decoder and inverse lookup, the dataclass field order, and the numbering comprehension imported by `child`. It translates the loop arithmetic and weight expression into Lean terms. It also checks the pattern builder and slot-writing loop used in packing. `PythonPacketSlot.labels` proves the emitted slot selects the original row and column symbols for both equal and unequal label pairs. `ChildWireNumbering.contraction` transports child assignments through the dense identifier dictionary, retaining both half-wires for a group when applicable. Original and packet port reads use the inverse map. The normal packet entry evaluates its source linear form through `source_moment`. The source gate checks that loop, and `SourceMoment.source_value` proves its masked modular power sum equals the mathematical residue in ℤ/(2^p) for every column occurrence and Boolean assignment.

The translator and its interpretation of the restricted Python syntax remain trusted. These results apply to the standard generator on ordinary natural inputs, with unchanged Python built-ins, a fixed layout and a budget that permits completion. Alternative experimental generators, exception paths, callback mutations and the CPython implementation itself lie outside the source model.

## Completing the whole-executor theorem

1. The default iterator, padded contribution identity, and child wire numbering now have proofs. Complete the refinement of the remaining constructor code, including vertex order, packet recipe inputs, signed integer coordinates and creation-time lifts.
2. Prove the conditional-expectation label choices and the padded packet inventory satisfy the request invariants for the actual Python encoding. The slot bounds and orientation proof cover the innermost encoder loop. The offset, copy-rank bijection and full inventory still need to connect to the deterministic packing theorem.
3. Refine the ring operations, Newton reconstruction, modular inversion and rational Hermite weight generator. Compose them with the existing all-depth parent and recovery theorem.
4. Define a single operational trace for the normal recursive entry point. Count each computed interpolation point once, include policy refusal explicitly, and derive the call-tree bound from the padded iterator and the schedule. Account for the ring and rational temporaries, original entry queries, shared tensor descriptions, event delivery and each unfinished sum and product.
5. Apply the bit-time and peak-space theorems to that trace, then repeat source and proof replay. Practical solver performance is a separate measured outcome.

## Replay

From the project directory run `bash scripts/check_mode_count_lean.sh`. The gate verifies the source translation, builds the entire Lean proof project and audits its named theorem dependencies. Run `PYTHONPATH=src python3 -m pytest tests/test_manuscript*.py tests/test_openai_paper_conformance.py` for the manuscript and pinned-source regressions. The release archive includes the exported proof dependencies and the independent checker receipt.
