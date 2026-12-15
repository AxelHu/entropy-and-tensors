<!-- 91 convex -->
# Short stars and long matchings: the simplex is not extremal

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/VertexPairs.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Let $S(P)$ be the length of a shortest star **centered at an input
point** and let $M(P)$ be the length of a longest perfect matching.
For every Euclidean dimension $d\ge 2$ we construct a set of
$40(d+1)^2$ **distinct** points with

$$
\frac{S(P)}{M(P)}>\frac{2(d+1/6000)}{d+1}.
$$

In particular the simplex lower bound $2d/(d+1)$ is not sharp. This
answers the question suggested for this comparison by [Fekete and
Meijer, Table 1 and §7](https://doi.org/10.1007/s004540010007). It is
separate from their numbered conjectures. For the **free** center see
[paper 83](../steiner-matching/); for comparing the two stars see
[85](../star-ratio/) and [89](../polygon-star/).

## Two planar witnesses

- **54 points, ratio above 1.334639.** Start with 17 copies of each
  corner of an equilateral triangle and the three arc midpoints of
  its Reuleaux triangle. [Triangle](../../formal/VertexPairs/Triangle.lean)
- **138 points, ratio above 1.33507.** Give each of twelve locations
  a price. Every pair costs less than the sum of its prices. Summing
  prices bounds the matching without optimizing over pairings.
  [Coordinates](../../formal/VertexPairs/Table.lean) ·
  [integer checks](../../formal/VertexPairs/Rows.lean) ·
  [dual bound](../../formal/VertexPairs/Dual.lean).

All three examples use strict inequalities, so the copies can be
separated by a small perturbation. The optimum remains unknown.

## Verification

The three existence statements, including distinctness, are formalized
end to end. The Lean statements count each matched edge twice, using
a permutation or, in the two diameter tests, even an arbitrary map.
The price table is verified with kernel reduction. The asymptotic
optimization of the proportions is a paper calculation only.

From the repository root in the pinned Lean 4.29.0 environment:

~~~sh
lake build VertexPairs
lake env lean -t0 -DwarningAsError=true papers/vertex-pairs/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/vertex-pairs/Audit.lean
lake env leanchecker --fresh -v VertexPairs
~~~

The standalone statement and audit files are not inputs to the proofs.
The audit traverses 11 local modules (109 declarations, including 79
proof constants) and allows only `propext`, `Classical.choice` and `Quot.sound`.
