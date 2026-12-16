# Entropy and tensors

Research preprints and Lean proofs by **AxelHu, with Dot**.

**[Browse all papers](papers/README.md)** · [Lean proof map](formal/README.md) · [Reproduce the checks](tools/README.md)

Each title in the catalogue leads to a short account of the result, the PDF,
the LaTeX source and what has (and has not) been formalized. These are
preprints, not peer-reviewed publications.

**[Exact overlaps and full slices](papers/similarity-guide.md)** · Hochman’s Conjecture 1.3 for self-similar sets in any Euclidean dimension, the stronger fixed-direction conclusion and the entropy formula for self-similar measures. [Lean statements](papers/fixed-slices/Statement.lean) · [Unified paper and standalone Lean proofs](https://github.com/AxelHu/exact-overlaps).

The series continues from no. 129 in [Mathematics research](https://github.com/AxelHu/math-research).
Earlier papers retain their original numbers and links here.

## By subject

<a name="a-rank-test-for-torsion-and-the-gap-between-abelian-and-mixed-linear-entropy"></a><a name="what-lean-verifies"></a><a name="sylow-coordinates-for-finite-groups-secret-sharing-and-the-geometry-of-code-tensors"></a><a name="what-lean-verifies-1"></a><a name="elementary-covers-and-the-operational-power-of-homomorphic-network-coding"></a><a name="what-lean-verifies-2"></a><a name="forcing-entropy-profiles-by-perfect-secret-sharing"></a><a name="what-lean-verifies-3"></a><a name="duality-changes-the-optimal-information-ratio-of-perfect-secret-sharing"></a><a name="what-lean-verifies-4"></a>

**[Entropy, codes and secret sharing](papers/README.md#entropy-codes-and-secret-sharing)**

Finite groups, entropy cones, networks, duality and fractal dimensions.

<a name="ingletons-inequality-for-finite-groups-of-nilpotency-class-at-most-three"></a><a name="what-lean-verifies-5"></a><a name="ingletons-inequality-for-odd-order-abelian-by-cyclic-groups"></a><a name="what-lean-verifies-6"></a><a name="local-triangles-and-the-entries-of-ingleton-offenders"></a><a name="what-lean-verifies-7"></a><a name="sharp-characteristic-subgroup-bounds-and-polynomial-commuting-probability"></a>

**[Ingleton and finite groups](papers/README.md#ingleton-and-finite-groups)**

Subgroup inequalities, characteristic subgroups and commuting probability.

<a name="quadratic-obstructions-to-subgroup-triples-in-two-step-groups"></a><a name="sharp-triple-product-ratios-for-cyclic-by-cyclic-groups"></a><a name="solvable-covers-and-the-two-triple-product-ratios"></a><a name="near-tilings-and-the-triple-product-property"></a><a name="binomial-rigidity-for-tight-triple-product-packings"></a><a name="matching-vectors-and-the-triple-product-property"></a><a name="prices-on-zero-sum-free-sequences-and-finite-differences"></a><a name="character-detection-and-the-triple-product-property"></a><a name="prescribing-character-flags-in-finite-groups"></a>

**[Triple products and character bounds](papers/README.md#triple-products-and-character-bounds)**

Packings, matrix multiplication, zero-sum sequences and character data.

<a name="catalytic-css-reduction-and-the-signs-of-graph-tensors"></a><a name="polynomial-replica-bounds-and-the-sign-problem-for-qubit-stabilizers"></a><a name="seven-parties-detect-polarizations-of-finite-systems"></a><a name="four-copies-and-the-order-of-catalysts"></a><a name="wire-moments-on-graph-tensors"></a><a name="dyadic-lifting-and-ordered-isometry"></a>

**[Graph tensors, catalysts and isometry](papers/README.md#graph-tensors-catalysts-and-isometry)**

Code tensors, replicas, stabilization and quadratic maps.

<a name="the-exact-cost-of-symmetry-in-multipartite-covers"></a><a name="slice-rank-under-field-extension-sharp-descent-and-imperfect-field-counterexamples"></a>

**[Covers and rank descent](papers/README.md#covers-and-rank-descent)**

Symmetry, scalar extension and the cost of multilinear decompositions.

**[Bias and polynomial laws](papers/README.md#bias-and-polynomial-laws)**

Inverse theorems, probability spectra, rigidity and finite models.

**[Convexity, tolerance and set systems](papers/README.md#convexity-tolerance-and-set-systems)**

Valued fields, deletion budgets, Leray numbers and critical hypergraphs.

## Reproduction

See the [build, kernel replay and finite-check instructions](tools/README.md).
For example, `lake build SliceDescent` still uses the same module name.
Proof sources live in [formal/](formal/). Two root links remain for
citations printed in earlier copies of [paper 12](papers/neumann-gap/)
and [paper 13](papers/flag-packing/).

[MIT license](LICENSE)
