<!-- 100 entropy -->
# Which box-like systems attain the affinity dimension?

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/OrientationRates.lean) · [Audit](Audit.lean)

A criterion in terms of three exact entropy rates for proximal planar box-like systems that interchange the axes. With projective freeness, equality holds up to the ambient cap, without a dimension threshold or exponential separation. The two projection components have different dimensions below the transition. A strongly separated system of 17 maps shows that full projections as sets do not suffice.

[Käenmäki, Prokaj, Simon and Troscheit, Question 1.4 and §1.5](https://arxiv.org/pdf/2611.09066#page=8)

The lower bounds for the entropy criterion and the measure formulas use [the affine Markov theorem](../affine-overlap/paper.tex), §7. The two-scale covering argument in §5 for the strict dimension gap is independent of this theorem.

## Verification

**Selected results, not an end-to-end proof.** Given the dimension formula, the lift inequalities and the tie condition, Lean checks equality exactly at the three ordered entropy tests, including the equal-exponent endpoint. It does not formalize the pressure, the lift, the dimension theorems or the gap examples.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build OrientationRates
lake env leanchecker --fresh OrientationRates
lake env lean -t0 -DwarningAsError=true papers/orientation-rates/Audit.lean
~~~
