<!-- 87 convex -->
# The planar star Steiner ratio is $4/\pi$

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PlanarStar.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

How much longer can a Euclidean star get if its hub must be one of
the input points? In the plane, the least constant valid for all
finite sets is **$4/\pi$**. Regular polygons approach it from below.

This gives the upper bound in [Fekete and Meijer's Conjecture 1](https://doi.org/10.1007/s004540010007).
Together with the [higher-dimensional proof](../star-ratio/), it
gives the spherical mean chord in every dimension $d\ge2$, as in
[Dumitrescu–Tóth–Xu, Conjecture 2](https://arxiv.org/pdf/0806.4858#page=9).

For $n$ planar sites, positive masses normalized to $\sum_i\mu_i=1$,
and any comparison center $y$, there is a site $x_i$ such that

$$
\sum_j \mu_j |x_j-x_i|
\le \left(\frac4\pi-\frac{(\sum_j\mu_j^2)^2}{20000}\right)
   \sum_j \mu_j |x_j-y|.
$$

In particular the deficit is at least $1/(20000n^2)$, of the correct
order. This does **not** prove the proposed exact bound
$\frac2n\cot(\pi/(2n))$ for each fixed $n$
([Dumitrescu–Tóth–Xu, Conjecture 1](https://arxiv.org/pdf/0806.4858#page=6)).

## Where the difficulty enters

At an extremum, separating the possible first variations produces
a second distribution on the directions. The original distribution
is balanced; the second need not be. Removing the first harmonic of
the chord kernel lets a radial perturbation penalize their discrepancy.
The remaining local inequality is affine in one distribution. It
suffices to prove it on balanced triangles with a fourth direction
as observer.

- [Separation](../../formal/PlanarStar/Separation.lean),
  [first harmonics](../../formal/PlanarStar/Projector.lean),
  [radial test](../../formal/PlanarStar/Tilt.lean).
- [Three-term reduction](../../formal/PlanarStar/Cone.lean),
  [chamber](../../formal/PlanarStar/Chamber.lean),
  [positivity by continuity](../../formal/PlanarStar/Connected.lean).
- [Polynomial bounds](../../formal/PlanarStar/Budget.lean),
  [packed integer computation](../../formal/PlanarStar/Exact.lean),
  [elimination](../../formal/PlanarStar/Elimination.lean),
  [certificate](../../formal/PlanarStar/Certificate.lean).
- [Regular polygons](../../formal/PlanarStar/Regular.lean)
  and the [planar spherical average](../../formal/PlanarStar/CircleMean.lean).

## Verification

The weighted estimate, its cardinality consequence, the polygon
sums and the sharp constants are formalized end to end. The Taylor
expansion of the polygon ratio is a paper calculation. The determinant
check uses `decide +kernel`, not an external solver or a native decision
procedure. The packed evaluation is memory intensive; allow several
minutes and several GiB of RAM.

From the repository root with the pinned Lean 4.29.0 dependencies:

```sh
lake build PlanarStar
lake env lean -t0 -DwarningAsError=true papers/planar-star/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/planar-star/Audit.lean
lake env leanchecker --fresh -v PlanarStar
```

The [statement](Statement.lean) exposes five theorems using mathlib
notions. The [audit](Audit.lean) checks all declarations of the 78
local modules (57 here and 21 in StarRatio), including private ones,
and prints 27 entry-point axiom reports. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. Neither file is
imported as a proof input.
