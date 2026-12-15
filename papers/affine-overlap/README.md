<!-- 68 entropy -->
# Exact overlaps for affine measures with zero linear entropy

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/AffineOverlap.lean) · [Modules](../../formal/AffineOverlap/)

Consider a finite system of affine maps on a real vector space,
$f_a(x)=A_ax+b_a$, with invertible linear parts. Let the letters
be independent, with positive probabilities $p_a$, and write
$L_n=A_{W_0}\cdots A_{W_{n-1}}$ for the linear product.
Assume

$$
\lim_n n^{-1}\mathbb E\log\lVert L_n\rVert<0,
\qquad
\lim_n n^{-1}H(L_n)=0.
$$

The second condition concerns exact linear products, not translations.
It holds for every commuting family and for some noncommuting families,
including the pair of upper triangular shears in §1. Individual maps
may expand.

## Formula

For a subspace $V$ invariant under all the matrices, let
$c(V)=-\sum_a p_a\log|\det(A_a|_V)|$. Write $R_V$ for the entropy
rate of exact affine compositions on the quotient by $V$.
For the random coding $Y$ and every invariant subspace $U$,

$$
I(W_0;Y\bmod U)=
\min_{V\supseteq U\ \mathrm{invariant}}
   \{c(V)-c(U)+R_V\}.
$$

The Lyapunov filtration $E=U^0\supsetneq\cdots\supsetneq U^m=0$
is deterministic. With exponents $-\chi_1>\cdots>-\chi_m$ and
$s_j=I(W_0;Y\bmod U^j)$, the almost sure local dimension is

$$
\dim\mu=\sum_{j=1}^m (s_j-s_{j-1})/\chi_j.
$$

The paper also treats finite strongly connected Markov graphs with
state-dependent invariant subspaces. The statements concern dimension,
not absolute continuity. The zero-entropy condition on linear products
cannot simply be discarded. For example, if all maps fix zero, the
measure is concentrated at zero regardless of how fast the entropy
of the matrices grows.

In [the diagonal argument](../diagonal-overlap/) the same scales can
be read in either order. In the matrix setting, adding an older block
on the right of a product need not expand a given vector. We use a
finite basis of actual words in the matrix algebra to measure an
entire family of images of that vector. A randomly chosen short
intervening word then tests one of those images in the original
process.

## Lean coverage

**The projection information and dimension formulas are manuscript
theorems.** Lean checks the following estimates used in their proof.
The finite-law library uses natural logarithms.

- [WordBasis](../../formal/AffineOverlap/WordBasis.lean) and
  [Matrix](../../formal/AffineOverlap/Matrix.lean):
  a basis using actual monoid elements, inverse closure in the
  finite-dimensional algebra, and upper and lower quadratic bounds
  for right extensions by elements of that monoid.
- [BallBudget](../../formal/AffineOverlap/BallBudget.lean),
  [TailBudget](../../formal/AffineOverlap/TailBudget.lean) and
  [Dispersion](../../formal/AffineOverlap/Dispersion.lean):
  logarithmic ball losses, dyadic tails and the sums of first and
  second moments for any finite time horizon. Pseudometrics at
  successive times grow by a factor of at least two. The couplings
  have the same two marginals and are supported on pairs at distance
  at most one. No consistency between the couplings is needed.
- [LargeJump](../../formal/AffineOverlap/LargeJump.lean):
  the finite large-jump sum after the margin bound in §4. Each jump
  is independent of the current pseudometric, not necessarily of
  the path. Here both the auxiliary scale sum and the set of jump
  sizes are finite.
- [GuardPath](../../formal/AffineOverlap/GuardPath.lean):
  the guard and pair estimates combined. Each partition has diameter
  at most one in its own orbit metric; partitions need not be nested.
  Each guard weight lies between a common $c\ge0$ and one.
  For a law of entropy $H$, let $T$ be the time sum of the weighted
  squared distances and $D$ the sum of the unweighted orbit distances.
  The distances are between independent samples conditional on the
  cell, averaged over cells. The theorem gives, for each integer
  $a\ge0$,

  $$
  T\le16H/\log 2,\qquad
  cD\le c(4a+16)2^{-a}H/\log 2+2^aT .
  $$

The step from the random coding to these finite models, the
integration over shifted grids, the complete variance lower bound,
the probabilistic limits and [Feng's dimension theorem](https://arxiv.org/abs/1901.01691)
are not formalized here. See also the [earlier scalar threshold
integral](../../formal/RealOverlap/TestArea.lean).

From the repository root, with the pinned dependencies:

```sh
lake exe cache get
lake build AffineOverlap
lake env lean -t0 -DwarningAsError=true papers/affine-overlap/Audit.lean
lake env leanchecker --fresh -v AffineOverlap
```

The [audit](Audit.lean) checks all local declarations in the import
closure for unsafe definitions, new axioms and transitive axioms
outside the usual three. The last command replays the kernel
declarations including imported dependencies; it does not check
manuscript-only statements.
