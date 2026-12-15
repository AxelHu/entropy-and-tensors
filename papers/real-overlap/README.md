<!-- 64 entropy -->
# Exact overlap formulas for ergodic projections and L^q dimensions

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/RealOverlap.lean) · [Modules](../../formal/RealOverlap/)

Take a finite family $x\mapsto b_a+r_a x$ on $\mathbb R^d$
with scalar multipliers and **any stationary ergodic** letter law.
Suppose the nonzero multipliers are algebraic, or their absolute
values are integer powers of a single real base. Translations
are arbitrary. When $\chi=-\mathbb E\log|r_a|>0$, even allowing
expanding letters, the coding law satisfies

$$
\dim\mu=\min_{V\le\mathbb R^d}\{\dim V+R_V/\chi\}.
$$

Here $R_V$ is the entropy rate of **exact** composed maps on the
quotient by $V$. No separation is assumed. On the line the answer
is $\min(1,R_0/\chi)$. The dimension is almost sure local dimension,
not an assertion of absolute continuity when the answer is one.

For strictly contracting letters:

- On the line, every nonempty closed two-sided subshift under these
  ratio assumptions carries an ergodic law of full projected
  dimension. Its projected set has equal Hausdorff and box
  dimensions, given by pressure on distinct maps (§7).
- For iid letters and $1\le q\le\infty$ the same minimum works for
  $D_q$, with $R_V/\chi$ replaced by the exact order-$q$ rate per
  unit of precision. Stop at first passage of the accumulated
  negative log contraction, not at fixed word length (§8).
- For $0\le q<1$ the formula uses weighted flags of quotients.
  This holds for powers of a common base, and for algebraic ratios
  under the same-side condition at every place in Theorem 1.3.
  At zero it gives the Hausdorff and box dimensions of the
  attractor (§§9–10).
- A separate variational formula above one applies to weak Gibbs
  cylinder weights on **arbitrary** closed subshifts and contracting
  similarities, including rotations, without an arithmetic or
  separation hypothesis (Theorem 8.1). It uses the actual coding
  dimensions of ergodic inputs, not an exact-overlap formula in
  that generality.

The proof adapts the [p-adic](../padic-overlap/) packet argument.
To pay for real carries, the old noise is amplified many times
and its entropy gain is recovered in short windows inside a long
packet. A threshold calculation from
[Kittle and Kogler](https://arxiv.org/abs/2610.10511) controls
the loss when different blocks use disjoint sets of scales.
The unrestricted real-line iid Shannon formula was previously
proved there and by
[OpenAI](https://github.com/openai/math/tree/main/preprints/The-entropy-rate-dimension-formula-for-self-similar-measures-on-the-line-September-24-2026).

**Lean scope.** [TestArea](../../formal/RealOverlap/TestArea.lean)
proves the integrated threshold inequality of §3 for arbitrary
finite-support real laws, including integrability over the real
cut. In nats the bound is $36\sqrt{D(X)D(Y)}$ where $D$ is mean
distance to an independent copy.
[Multiplicity](../../formal/RealOverlap/Multiplicity.lean) gives
the repeated-entry entropy bound in §11. Given the fixed-parameter
scale-overlap inequality, [SparseMass](../../formal/RealOverlap/SparseMass.lean)
proves the finite independent-sampling obstruction with repeated
list entries. These use finite-law infrastructure from
[PadicOverlap](../../formal/PadicOverlap/). The threshold-to-grid,
dynamical, asymptotic, optimization and dimension arguments are
manuscript proofs, not end-to-end Lean verification.
