<!-- 90 entropy -->
# Triangular self-affine measures with a slow or neutral invariant direction

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Finite Lean lemmas](../../formal/SlowDirection.lean) · [Standalone statements](Statement.lean) · [Audit](Audit.lean)

Consider a finite iid family of contracting triangular maps

$$
F_i(x,y)=(a_i x+u_i,b_i y+c_i x+v_i),\qquad 0<|a_i|,|b_i|<1.
$$

Let $\chi=-\mathbb E\log|a_i|$ and $\eta=-\mathbb E\log|b_i|$.
This paper treats $\chi\ge\eta$: the invariant vertical direction
is slower, or the exponents coincide. See [Triangular self-affine
measures and the central coordinate](../triangular-rates/README.md)
for the other order.

Assume that the horizontal projection is not a point and that
there is no $r$ with $c_i=(a_i-b_i)r$ for every $i$.
The exceptions reduce to a scalar system and a [commuting
system](../affine-overlap/README.md), respectively.
Write $h$ and $h_X$ for the exact entropy rates of the full
maps and of the horizontal maps. Words giving identical maps
are counted with their combined weights. Set

$$
s=\min(h,\eta+h_X,\eta+\chi),\qquad p=\min(h,\eta).
$$

Then the measure $\mu$ is exact dimensional and

$$
\dim\mu=\frac p\eta+\frac{s-p}\chi.
$$

When $\chi>\eta$, the projection along the random fast line is
also exact dimensional, of dimension $p/\eta$, for almost every
direction with respect to the stationary dual law. There is no
separation assumption. For context see
[Hochman–Rapaport, Remark 1.8](https://doi.org/10.4171/JEMS/1127).

The proof first freezes the slope by revealing a long preceding word.
It then uses a sheared grid to measure what an old block can contribute
beyond its own resolution. At equal exponents the random slope need
not be stationary. The proof uses a time average and a determinant test
in which the empty word and words of length at most two suffice.

## Lean coverage

The dimension formulas and the entropy arguments are **manuscript
proofs**. The Lean library checks finite components:

- [Escape](../../formal/SlowDirection/Escape.lean) and
  [Triangle](../../formal/SlowDirection/Triangle.lean): quantitative
  displacement and the uniform two-step triangle, including the limit
  at infinity.
- [Freeze](../../formal/SlowDirection/Freeze.lean) and
  [Probes](../../formal/SlowDirection/Probes.lean): perturbation of
  the frozen projection and two robust weighted readings.
- [Maps](../../formal/SlowDirection/Maps.lean),
  [Ages](../../formal/SlowDirection/Ages.lean) and
  [Join](../../formal/SlowDirection/Join.lean): transport through a
  suffix, uniform bounds on chronological cross terms, and bounded
  ambiguity of the joined sheared cells.

From the repository root:

~~~sh
lake exe cache get
lake build SlowDirection
lake env lean -t0 -DwarningAsError=true papers/slow-direction/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/slow-direction/Audit.lean
lake env leanchecker --fresh -v SlowDirection
~~~

The audit checks 8 local modules (88 declarations including 52 proof
constants), rejects unsafe declarations and local axioms, and permits
only `propext`, `Classical.choice` and `Quot.sound`. There are 22 audit
entries and three independent statement checks.
