<!-- 88 entropy -->
# Triangular self-affine measures and the central coordinate

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Finite Lean lemmas](../../formal/TriangularRates.lean) · [Standalone statements](Statement.lean) · [Audit](Audit.lean)

Consider a finite iid family of affine maps in triangular
coordinates

$$
F_i(x,y)=(a_i x+u_i,b_i y+c_i x+v_i),\qquad 0<|a_i|,|b_i|<1.
$$

Write $\chi=-\mathbb E\log|a_i|$, $\eta=-\mathbb E\log|b_i|$,
and assume $\eta>\chi$ and the horizontal projection is not a point.
Let $h$ and $h_X$ be the entropy rates of the full maps and the
horizontal maps, counting coincident words with their combined weights.
Set $x_*=\min(\chi,h_X)$.

**Test first for a common change of coordinates.** If
$z=y-qx^2/2-rx$ makes all maps diagonal, let $h_Z$ be the
entropy rate of the resulting $z$-maps. The answer is

$$
\dim \mu=x_*/\chi + \min(\eta,h-x_*,h_Z)/\eta.
$$

This includes a foliation by translated parabolas; excluding
a single supporting quadratic curve is not sufficient.
See [Parabolic layers](../parabolic-layers/README.md) and
[Hochman–Rapaport, Theorem 1.7](https://doi.org/10.4171/JEMS/1127).
Corollary 1.2 gives a corrected triangular statement. This concerns
neither the strongly irreducible theorem nor its hypotheses.

**Otherwise**, the answer is

$$
\dim \mu=x_*/\chi + \min(\eta,h-x_*)/\eta
$$

with no separation, algebraicity, or other arithmetic condition.
In both cases $h_X\le\chi$ makes the same two-term minimum
sufficient.

The proof lifts a prefix to its point and slope in the Heisenberg
group. Perturbing a block and passing it through one of three fixed
short words turns either horizontal change into a detectable
central change. If the centre is not saturated, reading any prefix
to a further $n$ bits beyond its natural resolution costs $o(n)$
bits, uniformly in the prefix length. Section 7 uses that uniformity
to join block reports and recover the two horizontal labels and
then the central one. An additional coordinate with separated
cylinders allows the [commuting entropy formula](../affine-overlap/README.md)
to be used with the reports as side information.

A separate argument conditions on the exact horizontal point.
It also gives the relative bound at the end of Section 8 for
either ordering of the exponents.

## Lean coverage

The dimension and entropy results are **manuscript proofs**.
The Lean library verifies finite components, not the whole
limiting argument:

- [Group](../../formal/TriangularRates/Group.lean) and
  [Line](../../formal/TriangularRates/Line.lean): group arithmetic,
  simultaneous substitutions, and cancellation of the cross terms
  under a one-dimensional variation.
- [Guard](../../formal/TriangularRates/Guard.lean),
  [Score](../../formal/TriangularRates/Score.lean) and
  [Error](../../formal/TriangularRates/Error.lean): three-point
  bounds, perturbation errors, and the ordered product estimate.
- [Evaluation](../../formal/TriangularRates/Evaluation.lean)
  and [Layers](../../formal/TriangularRates/Layers.lean):
  future evaluation, cell comparisons, the layer criterion and
  finite rate reductions.

From the repository root:

~~~sh
lake exe cache get
lake build TriangularRates
lake env lean -t0 -DwarningAsError=true papers/triangular-rates/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/triangular-rates/Audit.lean
lake env leanchecker --fresh -v TriangularRates
~~~

The audit checks 8 local modules (138 declarations, including
90 proof constants), rejects unsafe declarations and local
axioms, and permits only `propext`, `Classical.choice` and `Quot.sound`.
There are 18 audit entries and three independent statement checks.
