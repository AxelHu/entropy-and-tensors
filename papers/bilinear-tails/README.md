<!-- 61 laws -->
# Bilinear null planes: the upper tail below the saddle

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BilinearTails.lean) · [Modules](../../formal/BilinearTails/)

Let $X$ count the common null $r$-planes of $m\ge3$ independent uniform
alternating bilinear forms on $\mathbb F_q^{r+(m/2)(r-1)}$.
Put $\alpha=1+m/2$, $t=\lfloor\alpha\rfloor+1$, and
$j_*=(t-\alpha)r/(2\alpha)$. Let $Y_j$ be the number of
$r$-planes in one $(r+j)$-space and $A_j$ the expected number
of null $(r+j)$-spaces.

- For every integer $1\le j\le j_*+\varepsilon\sqrt r$ and
  fixed $0<\eta\le1$, the probability of $X\ge\eta Y_j$ equals
  $A_j$ up to exponentially small **relative** error, uniformly
  in the field. Conditionally, one such space accounts for all but
  an exponentially small fraction of the population.
  The [previous result](../bilinear-explosion/) covered only a
  window of order $\sqrt r$ around $j_*$.
- Every fixed real moment of order $\alpha<p\le t$ is given by
  a discrete Gaussian tilt around $(p-\alpha)r/(2\alpha)$.
  We also determine the change in the moment as the order varies
  across $\alpha$ on scale $1/r$, even for half-integer $\alpha$.
- The first exploding factorial moment, restricted to sufficiently
  small exponential populations, has an upper bound given by the
  Poisson factorial moment plus an exponentially small error.
  This is not a proof of [Methawisal's scalar Poisson conjecture](https://arxiv.org/abs/2609.14340).

## Formal proof and dependencies

The manuscript uses the bounded moment formula of [57](../bilinear-moments/)
and the two rank witness estimates and saddle result of [59](../bilinear-explosion/).
The new Lean library treats:

- [Index](../../formal/BilinearTails/Index.lean): a uniform finite
  bound on relations supported over every index-side subspace,
  using subset ranks and a column flag.
- [Bottleneck](../../formal/BilinearTails/Bottleneck.lean) and
  [NearFree](../../formal/BilinearTails/NearFree.lean): total witness
  rank and the dimension bound after quotienting by all relations
  missing a site. No general-position or field-size hypothesis.
- [ThreeSites](../../formal/BilinearTails/ThreeSites.lean) and
  [PrivatePair](../../formal/BilinearTails/PrivatePair.lean): a forced
  null space and scalar dimension bound for triples, and the rank
  payment available on adding a site.
- [BalancedDual](../../formal/BilinearTails/BalancedDual.lean),
  [WidthTwo](../../formal/BilinearTails/WidthTwo.lean),
  [Curve](../../formal/BilinearTails/Curve.lean) and
  [DeleteGap](../../formal/BilinearTails/DeleteGap.lean):
  normalized endpoint and rank-gap inequalities.

The remaining profile arguments, Ramsey selection, counting and
probability limits are in the paper, not a formal proof of the
asymptotic theorem.
