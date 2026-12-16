<!-- 124 arithmetic -->
# Diophantine approximation on self-affine and analytic attractors

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SymbolicMinima.lean) · [Audit](Audit.lean)

On every self-affine attractor of invertible contractions not lying in an affine hyperplane, almost every point is strongly extremal, with a logarithmic multiplicative bound. One may prescribe an analytic shift. The law on addresses need not be independent: each letter must have uniformly positive conditional probability after every prefix. No separation condition is imposed.

The argument controls all successive minima of analytic matrix observations. For affine systems, deviations from a deterministic convex polygon have exponential tails, uniformly over changes of scale. For nonlinear real analytic systems with two-sided Lipschitz bounds the exponent conclusion survives. See [smooth scales](../smooth-scales/) for the analytic small-ball input and [Schubert flags](../schubert-flags/) for the finite tree and subspace arguments.

The paper also gives full Hausdorff dimension consequences for planar self-affine sets and Barański sponges, using [the planar variational result](../planar-variational/) and [sparse switches](../sparse-switches/), respectively.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the depth-independent estimate for exceptional mass in Section 3 on finite path trees, by charging tests only at new marks. The tested estimates, geometry, analytic and Diophantine assertions are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SymbolicMinima
lake env leanchecker --fresh SymbolicMinima
lake env lean -t0 -DwarningAsError=true papers/symbolic-minima/Audit.lean
~~~
