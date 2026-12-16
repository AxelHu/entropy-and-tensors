<!-- 94 entropy -->
# The dimension of strongly irreducible planar self-affine measures without separation

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PlaneRenewal.lean) · [Audit](Audit.lean)

For strongly irreducible, nonconformal finite planar affine systems without a common fixed point, the dimension of a full-support Bernoulli measure is computed from the Lyapunov exponents and entropy rate of exact affine products. Every line projection has the expected dimension.

The attractor has equal Hausdorff and upper Minkowski dimensions, even in the presence of exact overlaps. With no exact coincidences these dimensions equal the affinity dimension capped at two.

The proof uses [the projective renewal argument](../projective-renewal/). The [planar variational principle](../planar-variational/) treats the remaining planar types as well.

## Verification

**Selected results, not an end-to-end proof.** Lean checks two deterministic steps of Section 4: the rank-two commuting field must be scalar and have a common fixed centre after the projective reduction, and a single witness suffices for the quantitative escape estimate given the two success counts. The reduction to these tests, probability estimates, and dimension theorems are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build PlaneRenewal
lake env leanchecker --fresh PlaneRenewal
lake env lean -t0 -DwarningAsError=true papers/plane-renewal/Audit.lean
~~~
