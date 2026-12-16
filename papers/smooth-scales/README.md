<!-- 118 entropy -->
# Positive quasi-lower dimension for smooth contracting systems

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SmoothScales.lean) · [Audit](Audit.lean)

Every non-singleton attractor of finitely many smooth bi-Lipschitz contractions of Euclidean space has **positive quasi-lower dimension**, without a separation or conformality assumption. One exponent works throughout the lower spectrum. Theorem 1.2 gives a finite differentiability threshold depending on the two metric contraction bounds.

The same scale estimate gives a relative sublevel bound for finite-dimensional spaces of real-analytic observations of analytic systems. It holds on every symbolic cylinder, for every address law with a common positive lower bound on conditional letter probabilities. The relative width must be exponentially small in the prefix length. This restriction matters: the [rational example in dimension three](../analytic-craters/) permits arbitrarily large gaps at smaller logarithmic scale ratios, and ordinary lower dimension can vanish.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the run charge and the discrete endpoint recurrence in Section 3, including the coefficient of the second term and the case of an additive error. The jet estimates, iteration of the recurrence, geometric and measure arguments are manuscript proofs.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SmoothScales
lake env leanchecker --fresh SmoothScales
lake env lean -t0 -DwarningAsError=true papers/smooth-scales/Audit.lean
~~~
