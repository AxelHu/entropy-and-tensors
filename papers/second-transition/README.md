<!-- 55 laws -->
# A second transition for random alternating tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SecondTransition.lean) · [Modules](../../formal/SecondTransition/)

Let $X$ count the $r$-planes annihilated in degree $k$ by a
uniform map $\Lambda^k\mathbb F_q^n\to\mathbb F_q^m$. Fix $k\ge3$,
let $r\to\infty$, $\log_q m=o(r)$, and suppose
$c=n-r=m\binom rk/r$ is integral. Take $t\sim\beta c/r$ and
write $h=k-1$. There are **two changes of scale** in the log
of the falling factorial moment. Put

$$
w_c=((k-2)/(k-1))^{1/(k-1)},\qquad
\beta_c=k/(k-hw_c-w_c^{2-k}).
$$

- Below $\beta_c$, the limit of $\log_q\mathbb E(X)_t/(rc)$ is
  $\max_{s\ge0}\{\beta s-((1+s)^k-1-s)\}$. This turns positive
  at the [first threshold](../factorial-threshold/) $h$.
  The construction puts all the sites in dimension $(1+s)r$
  up to rounding. See the [first window](../factorial-window/)
  for a finer multiplicative result at $h$.
- For all $\beta>0$, the limit of $\log_q\mathbb E(X)_t/c^2$ is
  $\max_{0\le w\le1}\{\beta((k-hw)w^h-w)-kw^h\}$. It is positive
  exactly for $\beta>\beta_c$. In this range, almost all the
  weight is carried by tuples sharing an approximate common core
  of dimension $w_*r$, where $w_*$ uniquely maximizes this expression.
  This concerns tuples weighted by their joint null probability,
  **not** typical realizations of the random map.

For $k=3$ the two breakpoints are $2$ and $9+6\sqrt2$.
At $\beta_c$ itself only the $c^2$-scale limit is asserted.

**Lean scope.** The finite optimization, stability estimates and
a geometric counting step are formalized. In particular:

- [Running balance](../../formal/SecondTransition/Running.lean),
  [rescaling](../../formal/SecondTransition/Radial.lean) and
  [control](../../formal/SecondTransition/Bounds.lean) price an
  ordered profile by its actual fresh directions.
- [Critical value](../../formal/SecondTransition/Critical.lean)
  and [uniform debit](../../formal/SecondTransition/Backbone.lean)
  give the exact second threshold for this optimization and the
  strict margin below it, including rank and balance errors.
- [Peak](../../formal/SecondTransition/Optimum.lean),
  [quantitative stability](../../formal/SecondTransition/Quantitative.lean)
  and [segments](../../formal/SecondTransition/Segments.lean)
  control near maximizers and how old directions are reused.
- [Mixed rank](../../formal/SecondTransition/Columns.lean),
  [compression](../../formal/SecondTransition/Cap.lean) and
  [exterior count](../../formal/SecondTransition/Saving.lean)
  bound the number of completions with many mismatched coordinates.
  Here the mixed arrays are given by their evaluations, and
  exterior spaces by alternating forms on the dual side.

The construction of the labels from the geometry, the use of the
[bounded-witness estimates](../exterior-entropy/), and the passage
to the random tensor, both asymptotic rates and the common-core
theorem are manuscript arguments.
