<!-- 115 entropy -->
# A planar real-analytic attractor of lower dimension zero

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SparseMarkers.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Four globally bi-Lipschitz real-analytic contractions of the
plane have a strongly separated attractor of lower dimension
zero. A sparse base-1024 expansion singles out an address.
At selected times a cubic observation of a cylinder is fed
into the next, with secondary digits controlling unwanted
near-cancellations. The construction gives arbitrarily large
relative gaps, not gaps at a prescribed power scale.

This proves that the negative answer to
[Fraser's Bonus question 2, p. 4](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=4)
holds with both analyticity and the smallest possible ambient
dimension. Compare the
[planar finite-regularity example](../staircase/) and
[three-dimensional rational example](../analytic-craters/).

## Verification

[Statement.lean](Statement.lean) specifies the maps and parameter,
uniqueness and nontriviality of the attractor, disjoint first-level
pieces, global surjectivity and analyticity, Euclidean metric bounds,
failure of uniform perfectness and failure of every positive lower
covering estimate. These are proved **end to end**. Irrationality of
the parameter and rational formulas for the inverse maps are additional
elementary observations in the paper.

From the repository root:

```sh
lake build SparseMarkers
lake env lean -t0 -DwarningAsError=true papers/sparse-markers/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/sparse-markers/Audit.lean
lake env leanchecker --fresh -v SparseMarkers
```

All 15 modules passed a clean build and kernel replay, including
a separate fresh replay. The audit covers 343 local declarations,
including 274 proof constants. Only the three standard Lean axioms
were found.
