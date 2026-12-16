<!-- 98 entropy -->
# There is no planar self-affine dimension gap

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PlanarVariational.lean) · [Audit](Audit.lean)

For every finite family of invertible affine contractions in the plane, the Hausdorff dimension of its attractor is the supremum of the dimensions obtained by coding independent, identically distributed words of one fixed length (allowed to vary in the supremum). Thus it equals the supremum over ergodic invariant coding measures. This does not assert that the supremum is attained.

Section 7 also proves continuity of both intermediate dimensions at the Hausdorff endpoint, with inverse logarithmic control of the error.

[Banaji, p. 4](https://arxiv.org/pdf/2612.11237#page=4) · [Das and Simmons, Definition 2.6 and Theorem 2.8](https://arxiv.org/pdf/1604.08166#page=7)

## Proof inputs

* Diagonal blocks: [the finite-scale diagonal theorem](../diagonal-dimension/).
* Free triangular blocks: [fast vertical](../triangular-rates/paper.tex) and [slow vertical](../slow-direction/paper.tex).
* Strongly irreducible, nonconformal blocks: [planar measure theorem](../plane-renewal/paper.tex).

This result is distinct from the [box-dimension counterexample](../oscillating-box/), which is not needed in the proof.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the cancellation identity for the centred height and the joint bound on all four entropy costs in Section 5, with an explicit finite error. Selection of a good term, the entropy estimates and the geometric variational argument are not formalized.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build PlanarVariational
lake env leanchecker --fresh PlanarVariational
lake env lean -t0 -DwarningAsError=true papers/planar-variational/Audit.lean
~~~
