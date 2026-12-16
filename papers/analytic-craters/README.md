<!-- 113 entropy -->
# Two rational contractions with lower dimension zero

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PowerCrust.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

A pair of globally bi-Lipschitz strict contractions of three-space has
a non-singleton, strongly separated attractor of lower dimension
zero. Both maps and their inverses are rational functions over
the rationals with no real poles. In particular the maps are
real analytic, and both Jacobian determinants are constant.

This strengthens the negative answer to
[Fraser's Bonus question 2, p. 4](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=4)
in [the planar finite-regularity construction](../staircase/).
Instead of flattening a function on infinitely many intervals, we
start with an arbitrary small gap. Iteration approximately squares a
scalar coordinate and magnifies the ratio of the two endpoints.
The last coordinate distinguishes nearby addresses without obscuring
the resulting gap. No gap at a prescribed power scale is asserted.

## Verification

[Statement.lean](Statement.lean) gives the explicit maps, Euclidean
distances, uniqueness of the attractor, separation, analyticity,
surjectivity, metric bounds and failure of every positive lower
covering estimate. These are proved **end to end**. The rational
inverse formulas and determinant observations are elementary
additional calculations in the paper.

From the repository root:

```sh
lake build PowerCrust
lake env lean -t0 -DwarningAsError=true papers/analytic-craters/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/analytic-craters/Audit.lean
lake env leanchecker --fresh -v PowerCrust
```

All 14 modules passed a clean build and kernel replay, including
a separate fresh replay. The audit covers 125 local declarations,
including 92 proof constants. Only the three standard Lean axioms
were found.
