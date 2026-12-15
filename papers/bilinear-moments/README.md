<!-- 57 laws -->
# Bilinear null planes: the last bounded moment

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BilinearMoments.lean) · [Modules](../../formal/BilinearMoments/)

Let $X$ count common totally isotropic $r$-planes of $m\ge3$
independent uniform alternating bilinear forms on $\mathbb F_q^n$,
where $n=r+\frac m2(r-1)$ is integral and $r\to\infty$.

- For fixed $m,q$, the falling factorial moments of integer order
  $t<1+m/2$ tend to $C_q^t$, with $C_q=\prod_{j\ge1}(1-q^{-j})^{-1}$.
  The paper identifies the first correction relative to the exact
  mean, uniformly in the field.
- At $t=1+m/2$ (even $m$), the limiting moment is **larger**:

$$
C_q^t+C_q\sum_{d\ge1}q^{-td^2}\prod_{j=1}^{d}(1-q^{-j})^{-t}.
$$

  Each term comes from a rare null $(r+d)$-space. Higher moments
  diverge by [Methawisal, Cor. 7.3](https://arxiv.org/abs/2609.14340).
  This does **not** settle his Conjecture 8.1 about convergence in
  distribution of the count: rare large values can affect a moment
  without changing the limiting law.
- The entire labelled set of null planes is close in total variation
  to an independent Bernoulli set of the same marginals **if and only
  if** $m\to\infty$, also when $q$ varies.

The tool behind the moment calculation applies to any subspace $A$
of linear maps from $Y$ to an $l$-dimensional space $E$ over a finite
field. Let $A_P$ consist of the maps into $P\le E$. Then the dimension
of the space of alternating $E$-valued bilinear maps on $Y$ whose
rows lie in $A$ is at most

$$
\sum_{j\ge1}\max_{P\le E}(\dim A_P-j\dim P)+O(l^3).
$$

The cubic order of the error cannot be improved in general.
For null planes, $A$ is the space of linear relations and the
prolongation bounds the dimension of the bivector relations.

## Scope of the formal proof

- [Prolongation](../../formal/BilinearMoments/Prolongation.lean)
  proves the explicit finite bound with error
  $(l+1)^2(l^4+2)+1$; [Rates](../../formal/BilinearMoments/Rates.lean)
  turns it into a slope bound for every dominating polygon.
- [Filtration](../../formal/BilinearMoments/Filtration.lean),
  [Polygon](../../formal/BilinearMoments/Polygon.lean) and
  [Profile](../../formal/BilinearMoments/Profile.lean) produce
  maximizing flags on arbitrary meshes and the deterministic debit
  in §2. [Final](../../formal/BilinearMoments/Final.lean) gives
  this inequality directly in terms of the two rank deficits, using
  dual coordinates. [Free](../../formal/BilinearMoments/Free.lean)
  shows that nonzero exterior deficit needs ordinary deficit at least two.
- [Blocks](../../formal/BilinearMoments/Blocks.lean) proves the
  simultaneous row and off-diagonal rank loss of §4 for a graph
  chart. [Link](../../formal/BilinearMoments/Link.lean) identifies
  the chart relation space with the intrinsic one.

The cubic sharpening and example, random chart and profile counts,
cluster estimates, asymptotics and probability conclusions are
manuscript arguments. The whole-set comparison uses the stopping
principle of [the exterior sieve](../exterior-sieve/).
