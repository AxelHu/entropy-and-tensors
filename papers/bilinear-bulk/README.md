<!-- 63 laws -->
# Two Poisson moments beyond explosion for bilinear null planes

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BilinearBulk.lean) · [Modules](../../formal/BilinearBulk/)

At the first-moment threshold, let $X$ count the common null
$r$-planes of $m\ge3$ independent uniform alternating bilinear
forms over $\mathbb F_q$. The first exploding integer moment is
$t=\lfloor1+m/2\rfloor+1$.

- Remove the event $X\ge q^{\delta r}$ for sufficiently small fixed
  $\delta>0$. Through order $t+1$ the **factorial moment measures**
  agree in absolute mass with the independent model up to exponentially
  small error, uniformly over finite fields. Positive excess remains
  exponentially small through order $t+2$ and, for $m\ge5$, through
  every integer order strictly less than $m^2/4+2$.
- At fixed $q$ every weak limit of the original counts has the
  Poisson moments through order $t+1$. Thus for $m=3$ even the
  third and fourth moments of every limit are forced, though the
  third and higher moments of $X$ diverge. This does **not**
  settle [Methawisal's scalar Poisson conjecture](https://arxiv.org/abs/2609.14340).
- Independent linear algebra result: a $b$-dimensional family of
  $p$ injectively linked alternating $r$-by-$r$ matrices of maximum
  total rank $R$ satisfies $2pb\le rR+o(rR)$ for fixed $p$, with
  explicit errors covering bounded $R$ and small fields.

**Formal scope.** Lean verifies the finite contraction budget,
the level and simultaneous small-rank inequalities, the paired
probe and graph estimates, and the main scalar optimizations.
For instance see [Breakdown](../../formal/BilinearBulk/Breakdown.lean),
[Levels](../../formal/BilinearBulk/Levels.lean),
[AltPeak](../../formal/BilinearBulk/AltPeak.lean) and
[Graphs](../../formal/BilinearBulk/Graphs.lean).
Finite-field counting, genericity, graph reductions, probability
and asymptotics are manuscript arguments. The earlier inputs are
[the last bounded moment](../bilinear-moments/),
[the dual witness count](../bilinear-explosion/) and
[the upper tail](../bilinear-tails/).
