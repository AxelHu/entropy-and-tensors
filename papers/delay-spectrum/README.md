<!-- 108 entropy -->
# Delayed digits and the spectra of free self-similar sets

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Terminal amplification](../triangle-clouds/paper.tex) · [Dimension formula](../similarity-dimension/) · [Lean library](../../formal/DelaySpectrum.lean) · [Audit](Audit.lean)

Fix integers $H\ge2$ and $B\ge64H^2$. The planar maps are
$(x,y)\mapsto ((x+i+\lambda j)/B,(y+v)/B)$.
Row $v=0$ allows all $B$ choices of $i$ and all $H$ choices of $j$.
Each of the other $B-1$ rows allows $i=0,H,\ldots,(H-1)H$ and $j=0$.

* Every irrational $0<\lambda<1$ gives a free semigroup and the same Hausdorff and box dimension $\log_B((2B-1)H)$. The quasi-Assouad dimension is strictly larger.
* Every parameter of finite irrationality exponent gives quasi-Assouad dimension two.
* For $\lambda=\sum_j B^{-N_j}$ with $\liminf N_{j+1}/N_j>1$, the answer is controlled by the maximal number of comparable delays. If that number is $k<\infty$, the answer is the box dimension after adding a horizontal base-$B$ Cantor set with digits $0,\ldots,k(H-1)$. Unbounded delay count gives two.
* We compute the full Assouad spectrum almost surely and also for $N_{j+1}/N_j\to\infty$. For any prescribed $M$, one can fix $B,H$ before varying $\lambda$ and obtain at least $M$ distinct quasi-Assouad dimensions.

For example, $B=256,H=2$ give Hausdorff dimension about $1.24965$. The quasi-Assouad dimension is about $1.32269$ for superlacunary delays, and two for any irrational algebraic parameter in the interval.

The proofs use the measure formula in *Exact overlaps for Euclidean similarities* and the finite entropy arguments of *A triangle with full quasi-Assouad dimension and terminal amplification*.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the interval extension by one digit, the bound and unique recovery for a nonzero row followed by a run of zeros, and the denominator identity in Section 6. The generating function derivation, clipping and dimension estimates are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build DelaySpectrum
lake env leanchecker --fresh DelaySpectrum
lake env lean -t0 -DwarningAsError=true papers/delay-spectrum/Audit.lean
~~~
