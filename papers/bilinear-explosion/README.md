<!-- 59 laws -->
# Bilinear null planes: the first exploding moment

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BilinearExplosion.lean) · [Modules](../../formal/BilinearExplosion/)

Let $X$ count common totally isotropic $r$-planes of $m\ge3$
independent uniform alternating bilinear forms on $\mathbb F_q^n$,
with $n=r+\frac m2(r-1)$ integral. Write $\alpha=1+m/2$ and
$t=\lfloor\alpha\rfloor+1$. The [previous paper](../bilinear-moments/)
treated the bounded integer moments. Here $t$ is the **first
unbounded order**. Divergence is known from
[Methawisal, Cor. 7.3](https://arxiv.org/abs/2609.14340).

For fixed $m$, uniformly in $q$ as $r\to\infty$, the ordinary
and falling factorial moments of order $t$ are both asymptotic to

$$
C_q^{t+1}q^{(t-\alpha)^2r^2/(4\alpha)}
\sum_{j\in\mathbb Z}q^{-\alpha(j-j_*)^2},
\qquad
j_*=\frac{(t-\alpha)r}{2\alpha},\qquad
C_q=\prod_{i\ge1}(1-q^{-i})^{-1}.
$$

- The relative error is exponentially small. Under the law tilted by
  $X^t$, almost all null $r$-planes lie in a single larger null space.
  Its excess dimension over $r$ follows the discrete Gaussian in the formula,
  up to exponentially small total variation error.
- Write $Y_j$ for the number of $r$-planes in an $(r+j)$-space. In a
  window of width proportional to $\sqrt r$ about $j_*$, the probability
  of $X\ge\eta Y_j$ for fixed $0<\eta\le1$ is asymptotic to the expected
  number of null $(r+j)$-spaces. This **does not** settle Poisson
  convergence of $X$ on its original scale.
- A key tool selects a **single simultaneous rank witness** in a
  space of vector-valued alternating maps, by nested row probes,
  followed by maximal-rank choices on successive affine fibres.

## Scope of the formal proof

[AffineRank](../../formal/BilinearExplosion/AffineRank.lean)
bounds the dimension of an affine family of alternating forms of
upper rank $k$ by $Nk/2$, without a lower bound on the field size.
[DualWitness](../../formal/BilinearExplosion/DualWitness.lean)
proves the simultaneous estimate from explicit row-detection budgets,
including existence of the probes.
[PrimalWitness](../../formal/BilinearExplosion/PrimalWitness.lean)
proves the scalar bound given a transverse space.
[ManyWitnesses](../../formal/BilinearExplosion/ManyWitnesses.lean)
proves a simultaneous rank-density lower bound by finite differences.

[Profile](../../formal/BilinearExplosion/Profile.lean) gives
the normalized hypotheses, with any finite set of slopes and their
multiplicities. [Endpoint](../../formal/BilinearExplosion/Endpoint.lean)
and [Optimal](../../formal/BilinearExplosion/Optimal.lean)
prove the entire variational conclusion: the sharp upper bound,
its necessary equality conditions, and a strictly negative local
rank coefficient at the maximum.

The passage from the filtration to row budgets, construction of
the transverse space, counting, limiting arguments and probabilistic
conclusions are manuscript proofs.
