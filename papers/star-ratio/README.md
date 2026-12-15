<!-- 85 convex -->
# The star Steiner ratio in dimensions three and higher

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/StarRatio.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

If the hub of a star must be one of the input points, how much does
the total length increase over the best unrestricted hub?

For every $d\ge3$ the sharp factor is the mean chord $c_d$ of the
unit sphere in $\mathbb R^d$. It is **$4/3$ in three dimensions**.
This settles [Fekete and Meijer's Conjecture 2](https://doi.org/10.1007/s004540010007)
and the [Dumitrescu–Tóth–Xu conjecture](https://arxiv.org/pdf/0806.4858#page=9)
in every dimension above two.

For positive masses $w_i$ at $n$ sites and any comparison center $y$,
some $x_i$ satisfies

$$
\sum_j w_j |x_j-x_i|
\le \left(c_d-\frac{1}{6144\,dLn}\right)
   \sum_j w_j|x_j-y|,
\qquad L=\left\lceil(2n)^{1/(d-1)}\right\rceil.
$$

The deficit has the right order $n^{-1-1/(d-1)}$, even for distinct
unweighted points. The planar estimate in this paper has since been
superseded by the [exact planar proof](../planar-star/), giving
$\rho_2=4/\pi$.

## Why the selector works

When the comparison center is not an input, sample a site with
probability proportional to its mass divided by its distance from the
center. This makes the radial coefficient of each positive angular
degree a positive semidefinite kernel. Centered angular tensor powers
then compare the expected cost to that of random directions. A single
integral in dimension three controls all higher dimensions.

- [Radial kernels](../../formal/StarRatio/Radial.lean),
  [tensor features](../../formal/StarRatio/Features.lean),
  [angular positivity](../../formal/StarRatio/Angular.lean).
- [Dimension comparison](../../formal/StarRatio/Compare.lean)
  and [inverse-radius inequality](../../formal/StarRatio/Selector.lean).
- [Distinct-point sharpness](../../formal/StarRatio/Sharp.lean)
  without any theorem on spherical designs.
- [High-degree test](../../formal/StarRatio/Gain.lean) and
  [explicit finite bound](../../formal/StarRatio/Finite.lean).

## Verification

The sharp constant for $d\ge3$ (as a spherical integral), its exact
three-dimensional value and the finite weighted inequality are
formalized end to end. [Statement.lean](Statement.lean) states the
three results with mathlib notions. The matching-order examples using
[Bondarenko–Radchenko–Viazovska](https://arxiv.org/abs/1009.4407),
the gamma evaluation and the planar numerical estimate are paper proofs.

From the repository root with the pinned Lean 4.29.0 dependencies:

```sh
lake build StarRatio
lake env lean -t0 -DwarningAsError=true papers/star-ratio/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/star-ratio/Audit.lean
lake env leanchecker --fresh -v StarRatio
```

The audit checks all 21 local modules, including private declarations,
and prints 22 entry-point axiom reports. It allows only `propext`, `Classical.choice` and `Quot.sound`.
Neither external file is imported as a proof input.
