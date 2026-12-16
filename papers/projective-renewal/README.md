<!-- 92 entropy -->
# An entropy test for Furstenberg measures without separation

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ProjectiveRenewal.lean) · [Audit](Audit.lean)

For a probability law on $\mathrm{SL}_2(\mathbb R)$ with a finite exponential moment generating an unbounded, totally irreducible group, the stationary projective measure for a discrete law of finite entropy has dimension $\min(1,h_{\rm RW}/(2\chi))$. The numerator is the entropy rate of exact products; no separation or algebraicity is assumed.

A nonzero nonatomic part of the driving law gives dimension one. Below full dimension the limit point generates the tail of the positions, without an entropy hypothesis.

The proof combines a radial test obtained by exponential renewal with an information argument that charges all resolutions to one observation. See also [the planar affine extension](../plane-renewal/).

## Verification

**Selected results, not an end-to-end proof.** Lean verifies the scale-counting step of Section 7. For any list decreasing by factors greater than two it proves that all subset sums are distinct, then bounds the list length from a prescribed finite coefficient alphabet. It does not construct the polynomial encoding or formalize projective renewal, the information estimates or the dimension and boundary statements.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build ProjectiveRenewal
lake env leanchecker --fresh ProjectiveRenewal
lake env lean -t0 -DwarningAsError=true papers/projective-renewal/Audit.lean
~~~
