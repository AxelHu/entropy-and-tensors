<!-- 86 entropy -->
# Parabolic layers in triangular self-affine systems

[PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ParabolicLayers.lean) · [Lean theorem](../../formal/ParabolicLayers/Witness.lean) · [Independent statements](Statement.lean) · [Audit](Audit.lean)

**A system can preserve an entire family of parabolas without its measure
living on any one of them.** This gives a counterexample to the *triangular*
[Theorem 1.7 of Hochman and Rapaport](https://ems.press/content/serial-article-files/32705?nt=1#page=14)
as printed, not to their strongly irreducible Theorem 1.1.

Use eight equally likely triples of bits $(i,j,k)$, put
$u=(i+\sqrt{2}j)/10$, and apply

$$
(x,y)\longmapsto(x/2+u,\ y/4+ux+u^2+k/10).
$$

In the coordinates $(x,z)=(x,y-x^2)$ the two components are independent:
$x$ has a density, $z$ is a two-digit base-four Cantor distribution.
The projection has dimension one; the plane measure has dimension
$3/2$ rather than the predicted $2$. The maps are exponentially
separated, and the two Lyapunov exponents in bits are $-1,-2$,
with the vertical direction contracting faster.

In the [rank-one step on p. 2439](https://ems.press/content/serial-article-files/32705?nt=1#page=79),
the image of the linear part of the affine direction field can be
vertical while its constant part is transverse. The second result
of the note classifies the resulting obstruction by a polynomial
change of coordinates. It does not assert a corrected dimension
formula outside this class.

## Lean coverage

- [The witness](../../formal/ParabolicLayers/Witness.lean) verifies the
  example with the matrix-norm separation convention in the paper
  (in fact distinct equal-length words separate every common input).
  It includes the affine probability equation, both singular-value
  limits in Euclidean norm, non-containment in any quadratic curve,
  projection and plane dimensions, and the strict numerical gap.
- [Dimension](../../formal/ParabolicLayers/Dimension.lean) gives local
  dimensions and both Hausdorff bounds. The product type uses
  the maximum metric; the plane local limit is checked for Euclidean
  balls as well. Natural rather than base-two logarithms occur in Lean.
- [Rigidity](../../formal/ParabolicLayers/Rigidity.lean) and
  [Field](../../formal/ParabolicLayers/Field.lean) classify the affine
  fields and verify the coordinate change.
- [Algebraic curves](../../formal/ParabolicLayers/AlgebraicCurves.lean) proves
  that this **same measure gives zero mass to the zero set of every nonzero
  real bivariate polynomial**, not just that no quadratic supports it. As in
  the paper, almost every vertical fibre is finite. At word length $n$, after
  fixing the middle binary stream and the tail, there are $2^n$ distinct
  abscissae and $2^n$ distinct ordinates per abscissa. Exceptional columns
  are roots of the leading coefficient; counting roots in the other columns
  bounds the fraction of hits by $(\deg_y P+\deg_x\operatorname{lc}_y P)2^{-n}$.
- The non-uniform variant and the comparison to left-invariant Riemannian
  distances remain paper arguments. The paper PDF's formal-scope paragraph
  describes the original release, before this supplementary proof.

From the repository root, with Lean and Mathlib 4.29.0:

```sh
lake exe cache get
lake build ParabolicLayers
lake env lean -t0 -DwarningAsError=true papers/parabolic-layers/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/parabolic-layers/Audit.lean
lake env leanchecker --fresh -v ParabolicLayers
```

The independent file spells out six statements with no project
definitions in their types. The audit checks the 206 local modules in
the import closure (2,071 declarations including 1,579 proof constants),
rejecting unsafe declarations, local axioms and dependencies on axioms
other than `propext`, `Classical.choice` and `Quot.sound`. It also
prints the axiom dependencies of 26 selected entry points.
