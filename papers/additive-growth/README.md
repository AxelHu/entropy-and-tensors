<!-- 78 entropy -->
# One-sided power growth for sumsets

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/AdditiveGrowth.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

All three theorems are proved end to end in Lean. They hold in any
finite-dimensional real normed space. The basic assumption on a set
$Y$ is that some fixed length $m+1$ and tolerance $\varepsilon>0$
rule out approximate arithmetic progressions: for every $y\in Y$
and nonzero step $v$, at least one $y+jv$ ($0\le j\le m$) is more
than $\varepsilon\lVert v\rVert$ away from every point of $Y$.

## What the theorems say

- **Finite growth.** If $B$ satisfies this assumption then
  $|B+A|\ge |B|\,|A|^c$ for every nonempty finite $A,B$.
  The positive exponent depends only on the space, length and
  tolerance. For $s$-separated $A$, only steps of length at least
  $s$ need to be tested.
- **Metric criterion.** Uniform avoidance by $Y$ is equivalent to
  the following estimate at every $s>0$, for some fixed $C,c>0$:
  whenever $A,B$ are finite and $s$-separated, $B\subset Y$, and
  balls of radius $s$ at the points of $U$ cover $B+A$, one has
  $|B|\,|A|^c \le C|U|$.
- **Arbitrarily many perturbations.** Suppose every point of
  $B+\sum_i A_i$ is within $\varepsilon s/16$ of a point of $Y$.
  If $B$ and the $A_i$ are finite and $s$-separated, and the balls
  at $U$ cover this sum as above, then
  $|B|\prod_i |A_i|^c \le C|U|$.
  Neither constant depends on the number of summands. The Lean
  version is the equivalent logarithmic inequality.

Uniformly disconnected spaces satisfy the geometric hypothesis
by a short [chain argument](../../formal/AdditiveGrowth/Chains.lean).
The proof also isolates a [test-family lemma](../../formal/AdditiveGrowth/Power.lean):
if several observations jointly distinguish branches of every
subset of the first input, the sum of their information gains
grows at least linearly with the logarithm of its size. Here the
observations are integer slopes. A [common Petridis subset](../../formal/AdditiveGrowth/Petridis.lean)
turns their gain into a bound for a single sumset. The last theorem
uses [rounding](../../formal/AdditiveGrowth/Budget.lean) and
[absorption of the loss](../../formal/AdditiveGrowth/Uniform.lean).

The discussion of box dimension, the application to separated
self-similar sets and the two examples in the final section are
paper-only. In particular, the power estimate is for set sizes,
not a single-channel Shannon entropy estimate for arbitrary laws.

## Reproduce the checks

With the repository toolchain and pinned dependencies:

```sh
lake exe cache get
lake build AdditiveGrowth
lake env lean -t0 -DwarningAsError=true papers/additive-growth/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/additive-growth/Audit.lean
lake env leanchecker --fresh -v AdditiveGrowth
```

The statements are in ordinary Lean and mathlib notation.
The standalone audit checks 23 local modules, including private
declarations, for unsafe declarations, local axioms and transitive
dependencies outside `propext`, `Classical.choice` and `Quot.sound`.
It also prints the axiom reports of 18 entry points. Neither the
statement file nor the audit is a proof dependency.
