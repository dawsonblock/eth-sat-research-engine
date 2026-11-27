# Recursive contraction and tapered precision

This note uses the manuscript vendored at revision
`c0865be78b8f4e810c6cb549b0a0c17523c95c9c` and the Lean modules in this tree.
Equation labels below refer to `paper/quantitative-contraction.tex`. The argument is
for exact arithmetic over the specified coefficient algebra.

## Recovering a lifted parent from local jets

Take the full grid of representatives from −L through L−1, L = 2^a, α = 2L,
1 ≤ u ≤ min(a,M), h = ceil(3M/u). A nonzero representative with valuation i
has multiplicity q(i) = h max(u−i,0). Work first in the lift field and apply
the construction to each coordinate in the basis U^j V^k. This permits
arbitrary jet length ℓ, including nilpotent V. All interpolation weights
are rational scalars. The number of scalar coordinates is eℓ.

Let E_t be the normalized product over other nodes with positive multiplicity.
Set x = −t/α and m = q(t)−1. In the local coordinate z, each factor is
(1+αz/(t−v)) raised to q(v). Since 0 < |t−v| < α, the ratio belongs to
the rationals integral at two. The normalized product has constant term one.
A reciprocal through order m is the sum of (1−E_t(t+αz))^j for 0 ≤ j ≤ m.
Its coefficients c_r are again integral at two and c_0 = 1.

Multiply the truncated local quotient by E_t in the original variable.
This polynomial has degree below the total multiplicity, has the correct residue
at t, and vanishes to the required order at every other node. The sum differs
from the target polynomial by a multiple of the product of all the local moduli.
The degree bound forces equality. There are L odd nodes, so the total multiplicity
is at least Lhu ≥ 3ML > M(2L−1), the degree limit for the deformed tensor.
The CRT step uses characteristic-zero lifts. Interpolation at ordinary integer
nodes directly modulo a power of two would require an additional justification.

For t of valuation i < u, write n = a−i and k = u−i. Consider the summands
q(v)(v₂(v)−v₂(t−v)) in v₂(E_t(0)). Nodes with v₂(v)<i contribute zero.
For each j from 1 to n the class with v₂(v)=i+j has 2^(n−j) elements, each
with v₂(t−v)=i. The class with v₂(t−v)=i+j has the same cardinality, each
with v₂(v)=i. Indeed either shell is one residue class modulo 2^(i+j+1)
inside a complete grid of length 2^(a+1). Neither shell contains its own
centre. These shells exhaust the unequal-valuation cases. Terms of multiplicity
zero can be included with weight zero. Summing the two classes gives
j 2^(n−j) (q(i+j)−q(i)) = −h j min(j,k) 2^(n−j).

Consequently A = −v₂(E_t(0)) = h S_k(n), where S_k(0)=0 and
S_k(n+1)=2 S_k(n)+(n+1)min(n+1,k). Induction up to k and then on n−k gives

    S_k(n) + (2k+6) 2^(n−k) + k(n+2) = 6·2^n.

For a scaled jet coefficient of order j the complete rational weight is

    w_j = E_t(0) Σ_{r=0}^{m−j} c_r x^(j+r).

Since v₂(x)=−(n+1), every term has valuation at least −G, where
G = A + m(n+1). The last weight is E_t(0)x^m and attains −G exactly.
Adding 2^(p+G) times an arbitrary integral coordinate to any supplied jet
changes the sum by an element of 2^p times the coordinate lattice. If the
last coefficient is independently changed by 2^(p+G−1), its error has
valuation p−1. This sharpness concerns independent full-jet lifts.
Because hu ≤ 3M+u−1 ≤ 4M and n ≤ a, G ≤ 6h2^n+4M(a+1).
The manuscript precision covers that loss. The executable checks rational
denominators against G at recovery. Its optional reduced-precision route now
uses the closed form directly, eliminating a preliminary reciprocal-series pass.
The default allocation follows the manuscript.

## A recursive step on wire occurrences

Use a separate identity for each wire and record its row and column endpoint.
A packet slot identifies one wire and supplies the slot at both ends. Under a
uniform independent labeling of vertices, two wires with four distinct endpoints
match label pairs with probability 1/D_arr. In the sum of squared loads their
centred contribution is zero. Each fixed wire shares a row or column with at
most 2Δ occurrences, counting itself and allowing parallel wires. Each such
ordered pair contributes at most one. Averaging gives variance at most 2MΔ.
Some labeling attains this bound. Assigning labels one vertex at a time to
minimize the conditional expected variance also attains it by the averaging
identity over that vertex. Given the packing size conditions, padding the maximum
load to a multiple of L uses at most 3M slots. At coordinate i each symbol
occupies at most 3M/64 real ports on each side.

In a packet let C(T) be the grid product. Cancel the factor T−(y−x) to form
the polynomial W_xy of degree 2L−1 with denominator C'(0).
At zero the entry is one on the diagonal and has an uncancelled zero off the
diagonal. For any fixed column bits X, the product of row selectors is
therefore the indicator Y=X. In the independent double sum defining F this
gives F(0)=Z(G). If tensor descriptions have different creation precisions,
freeze each entry's coordinate representatives at its own creation precision
before forming F. This avoids treating canonical lifts as ring homomorphisms.

At T=t+αζ, all kernel entries are two-integral. To see this remove the
factor indexed by y−x from αζ times the product of the other shifted factors.
The latter have explicit powers 2^v₂(t−s), whose sum of exponents equals
v₂(C'(0)) by translation of the complete grid. When y−x=t, remove αζ
instead. Otherwise the leftover power is a+1−v₂(t−y+x).

For a crossing tile y=y₀+2^(i+1)j, equality of the ith bits of y₀ and x
implies v₂(t−y₀+x)≤i. In the lift field let c=W_{x,y₀}(T) and
ρ=2^(i+1)/(T−y₀+x). Thus v₂(c)≥a+1−i and v₂(ρ)≥1. Restoring the omitted
linear factor in both kernel numerators gives W_xy(1−ρj)=c. Since 1−ρj
is a unit, the finite geometric expansion has coefficient cρ^b at j^b.
Its remainder W_xy(ρj)^N vanishes at precision p_t for N≥p_t.
This establishes the stronger weight a+1−i+b for each crossing tag.
The weight is a lower bound, so it is safe even if several terms cancel.

Local columns remain inside their group. The nonlocal linear form for a tag
is Σ_j j^b X_y within its source tile. Expanding one affine selector for
each real row chooses its local coefficient or exactly one tag. Group these
choices by their exponent vector β. A coefficient is the sum of the products
of entries of all choices with that histogram. It is divisible by
2^(Σ_Z w_Z β_Z), including after multiplication by old tensor values.
The local choice has weight zero and substitution value one. At precision p_t
all histograms of weight ≥p_t have zero contribution.

For each surviving β, the old tensors in group g depend only on that group's
bits. Inside each packet the target rows contribute the coefficient for their
assigned exponents. Each tag's source contributes its linear form raised to
its exponent. Multiplying these factors and summing over the bits of g gives
exactly the child contraction specified in `subsec:tensor-children`. Reordering
finite sums and products over the disjoint assignment sets gives the product
of these child contractions. This derives the parent identity. A tag with
no source columns contributes zero at a positive exponent. A packet with
no target rows contributes only the constant monomial. An empty group has
one empty assignment. All of these conventions follow from the same formula.

## Induction and branching

Induct strongly on the number of wire occurrences for **all** admissible
descriptions, depths, jet lengths and input precisions. The direct branch
is the defining assignment sum. For an active call, the child retains at
most 6M/64 ports; every retained port is one child wire. Old degrees are
preserved and a packet vertex has at most 2L≤Δ ports. Creation-time entries
are fixed. Thus each child meets the input conditions at its new precision
and has fewer wires. Apply the induction hypothesis at those input parameters.
The preceding finite-sum calculation then gives F(t+αζ) at every required
point. Binary-coordinate lifts have pairwise unit differences, so Newton
interpolation recovers the scaled polynomial modulo 2^p_t. The CRT and
precision calculation recover F(0) modulo 2^p, which equals the original
contraction. This is a mathematical derivation for the specified algorithm.
Its hypotheses include the active schedule's packing inequalities and
residue-field capacity at each active size, with the direct branch otherwise.

There are at most (3M/L)2^(i+1)=6M/D tags of each weight. Let K=6M/D and
P=p_t. For θ>0, the number of retained exponent vectors is at most
exp(θP) times the product of (1−exp(−θj))^(−K) over j≥1. The logarithm of
that product is bounded by K Σ_{h≥1} 1/(θh²), by expanding the logarithm
and using exp(θh)−1≥θh. Optimizing θ gives exp(O(√(KP))). With P≤34MD/u
this gives exp(O(M/√u)). The stronger weights only remove vectors. This
bounds tuple counts; the actual recursion tree must also include all nodes,
point evaluations, groups and local arithmetic. A theorem about the bit
operations and live storage of the executable requires their own cost models.

## What a recursive point now proves

Fix a precision ring with 2^p = 0 and put K = a+1. The executor evaluates
the grid product with one root d omitted. The complete grid has the same
derivative valuation at every node. If d = t, the remaining power of two
is zero in the exponent. Otherwise the exponent is K−v₂(t−d).
`Normalized.kept_exponents` proves this before natural-number subtraction.
`Normalized.lifted_grid_product` identifies the resulting product after
multiplication by the integer derivative. In the rational lift one can divide
by that nonzero integer. In the finite ring the mode proof goes directly
through the normalized products.

Along a crossing tile, shifting the root by 2^(i+1)j preserves v = v₂(t−d).
The normalized missing factor U changes to U−2^(i+1−v)j. Restoring the
missing factor in both products gives an equality with the same prefactor.
U is an odd integer plus a nilpotent multiple of two, hence a unit. Multiplying
by its inverse gives Wⱼ(1−ρj) = W₀, with ρ = 2^(i+1−v)/U. For either
first weight w = 1 or w = K−i the geometric tail from exponent p−w onward
vanishes. The proof uses natural subtraction, so it also covers w ≥ p and
an empty retained range.

`Packet.dense_network_children` gives the exact point identity for a
packet layout with specified rows, local contributions, source columns and
wire addresses. The left side sums the normalized Cauchy entries on every
crossing column. The right side constructs a bipartite child for each group
and sums over its retained Boolean wire assignments. Extracting a target
coefficient counts words of row choices with that nonlocal histogram. It
includes their multiplicities. The nilpotence proof uses the sum of all
packet costs. A bijection identifies the finite exponent box after filtering
with the full natural-exponent budget, including tuples with zero coefficient.
`Packet.split_columns` partitions each packet's actual column occurrences by
the local predicate and residue. With the manuscript packing bounds,
`Packet.child_decreases` proves 32 times the cardinality of the retained
wire type is at most 3 times the parent count. The result counts both ports
of an edge when both go to the same group.

`Packet.network_jets` interpolates these child contractions over the
working ring and recovers the complete normalized point polynomial. Its
inputs include the packet geometry, local polynomial degree limits, and
enough points with pairwise unit differences. The total degree estimate
is derived by counting real rows and factors in the grid. It does not
require any claimed numerical sample, parent value or interpolation identity
as a hypothesis. For the executor's binary coordinate grid,
`Creation.sample_grid_units` derives the unit differences from the
irreducibility and degree of the defining polynomial modulo two and the
grid capacity. It lifts a Bézout identity and uses nilpotence of two.

The coefficient algebra is modeled as two successive monic quotients, first
by the extension polynomial in U and then by V^ℓ. `Creation.reduce_coordinate`
proves that reducing an element commutes with reading either basis index.
`Creation.freeze_coordinate` puts the creation-time integer representatives
in both polynomial axes and proves that later reads at any higher precision
recover each original integer. This justifies retaining the creation precision
in an implicit packet entry. `Packet.map_pointPolynomial` transports the
entire local polynomial along a reduction homomorphism.
`Creation.local_jet_error` translates equality in the quotient by 2^p
into the scalar precision obligation used by Hermite recovery.
`Creation.zmod_represents` checks an integer representative against the
odd-denominator rational coordinate by cross multiplication in ZMod.
`Creation.parent_from_reduced_polynomials` then recovers a parent coordinate
when each integral local coefficient
equals the corresponding coefficient of the shifted global deformation.
Its joint weight can read both assignments, so the coordinate is taken
after multiplying tensor entries, including any mixed U,V contributions.

## Kernel and source correspondence

| Object | Lean declaration or executable site |
| --- | --- |
| Exact polynomial recovery from scaled jets over a commutative lift algebra | `Hermite.algebra_scaled_correct` |
| Integral normalized outer and reciprocal | `Hermite.reciprocal_over_subring` |
| Valuation of the concrete grid product and sharp local jet loss | `Hermite.grid_outer_valuation`, `Hermite.closedForm`, `Hermite.grid_sharp_jet` |
| Exact functional and modular recovery under the manuscript schedule | `Hermite.origin_functional`, `Hermite.tapered_recovery` |
| Cauchy origin identity and field expansion | `Deformation.at_origin`, `Deformation.geometric_entry` |
| Contraction of a rational parent from sufficiently accurate jets of its deformation | `parent_from_jets` |
| Newton interpolation from point values over a ring with pairwise unit differences | `PointInterpolation.newton_exact` |
| Weighted affine sum and regrouping over actual retained bits by packet | `filtered_parent_children`, `packet_children` |
| Multigraph variance, packet count and child bound | `exists_labeling`, `packet_count`, `child_edges` |
| Normalized grid, crossing expansion, conventional and stronger weights | `Normalized.lifted_grid_product`, `Normalized.crossing` |
| Natural mode budget, constructed graph contraction, local jets | `Packet.budgetEquiv`, `Packet.dense_network_children`, `Packet.network_jets` |
| Creation-time coefficients in the two-variable quotient | `Creation.reduce_coordinate`, `Creation.freeze_coordinate` |
| Executable | `src/veritas/research/manuscript/{recovery,cauchy,modes,children,executor}.py` |

## From a raw multigraph to recursive recovery

`Creation.integralKernel_map` clears the integer derivative in the integral
lift and proves equality to the shifted rational Cauchy polynomial. At
every node, `Creation.raw_lift_equality` then derives each Hasse coefficient
of the frozen network. It applies the coordinate map after multiplying the
vertex entries. This includes all interactions between the two algebra axes.

`RawLayout.raw_point_dense` classifies each column occurrence by packet,
owner and residue. Local columns enter the same-group sum exactly once.
Each occupied foreign tile contributes its crossing columns. The construction
retains the distinction between the row and column end of each wire.
`Creation.grouped_weight` transports the original graph's entries to the
groups and retains isolated vertices. The sum in `RawLayout.networkSampleWith`
constructs the child graphs and evaluates each through a continuation.
`Creation.node_from_children` reconstructs the reduced network polynomial
from those samples. `Creation.parent_from_children` uses only active
Hermite nodes, at their own working precisions, to recover every coordinate
of the input contraction modulo its requested power of two.

`Creation.run_correct` proves by induction on the wire count that the formal
evaluator returns the reduction of the direct Boolean contraction. The
induction hypothesis supplies the value of each child passed to the continuation.
`Creation.contraction_of_lift` justifies reading that value at creation
precision. The load and padded-inventory bounds give
`32 * childWires ≤ 3 * parentWires`. Combining recovered coordinates in both
monic polynomial bases gives equality of entire ring elements.

`Creation.scheduled_contraction` starts with a finite multigraph, a monic
integer defining polynomial of positive degree irreducible modulo two,
a positive truncation length, and a schedule choosing the direct branch
or an active request. Each active request specifies numerical bounds on
the graph, its precision, and the capacity of the binary sample grid.
It supplies no packet addresses, child values or interpolation identities.
`PacketAddress.admissible_packets` gives distinct addresses to all real
occurrences, including parallel edges. The construction exchanges orientation
and copy bits in unequal coordinates. Equal-symbol coordinates retain their
copy bits. `Creation.buildActive` takes the resulting labels and addresses,
uses the occupied tiles, and constructs the active-node grids. This constructor
selects the stronger initial weight a+1−i. The recursion theorem also accepts
the original weight 1. The Python option `strong_weights=True` selects
the stronger weight there.

## Complexity and executable correspondence

The Lean evaluator is a mathematical definition. Its label assignment and
coefficient sections use classical choice. The Python executor uses a
conditional-expectation labeler, a particular packet numbering, canonical
integer representatives, and a weighted odometer. Its default odometer emits
exponent vectors with cost below the node precision. Its certified variant
also enforces source and target support restrictions.
The proof permits different copy orderings and sums over occupied foreign
tiles. Transferring this correctness theorem to the Python source requires
a refinement proof through these representations and control flow.

`RawLayout.retained_count` bounds the cardinality of the filtered tuple
set occurring in the child sum. It encodes complete exponent vectors in the
positive-weight enumerator and bounds the number of tags at a fixed weight.
The explicit group indices give a conservative factor of 64 squared in
that multiplicity. Under the checked packing bound and the precision inequality
`p_t u ≤ C M D`, `RawLayout.retained_paper_bound` bounds the number of
retained vectors in the actual sample by `exp(128 π √C M / √u)`.
For the manuscript parameters, `RawLayout.scheduled_retained_bound` derives
the precision inequality with C = 34 from the entering precision envelope
and the stated size and depth conditions.
A cardinality bound does not account for the cost of generating each vector,
storing evidence, or evaluating an implicit child tensor. The Lean sum is
defined by filtering the ambient Cartesian product. The Python iterator
carries and resets exponents under the weight constraint. The subsequent schedule and source-refinement work discharges the path and
large-size packing premises, derives the per-call arity, and bounds modular
recovery storage. See [the executable contraction plan](EXECUTABLE_CONTRACTION_PLAN.md)
for the theorem statements and remaining work on the full trace and heap.

The packet evaluator now streams multiset permutations for the requested
coefficient. The cost proofs give exact histogram counts, polynomial
Hermite weight widths, a charge per child request, and a family bound for
grouped CNF networks. The local bit-cost premise and the scope of each
theorem are detailed in [Packet entries and recursive contraction cost](PACKET_ENTRY_AND_CONTRACTION_COST.md).

## Reproduction

The source archive contains the pinned Lean project, the manuscript, the Python
sources, and the validation inputs. From the project directory run

```sh
bash scripts/check_mode_count_lean.sh
PYTHONPATH=src python3 -m pytest -q tests/test_manuscript_executor.py tests/test_manuscript_certified_modes.py tests/test_manuscript_mode_domains.py tests/test_manuscript_review_regressions.py
```

The Lean gate requires the toolchain in `proofs_mathlib/lean-toolchain` and access
to the mathlib dependencies or their local caches. The Python regression uses pytest.
The stronger crossing weights are available through `contract(..., strong_weights=True)`.
