<!-- 49 laws -->
# The factorial threshold for random alternating tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/FactorialThreshold.lean) · [Modules](../../formal/FactorialThreshold/)

Take a uniform linear map $\Theta:\Lambda^k\mathbb F_q^n\to\mathbb F_q^m$
and count the $r$-planes annihilated by $\Theta$ in degree $k$.
Write $X$ for this count, $\mu$ for its expectation, and suppose
$c=n-r=m\binom rk/r$ is integral.

**Theorem 1.1** gives the missing side of
[Methawisal's Conjecture 8.2](https://arxiv.org/pdf/2609.14340#page=26).
Fix $k\ge3$ and $0<\beta<k-1$. Uniformly up to order $t\le\beta c/r$,
the expectation of the falling factorial $(X)_t$ equals
$\mu^t(1+O(q^{-\delta n}))$ for some $\delta>0$.
This works for all prime powers $q$ and even for $1\le m\le q^{c_0r}$
with $c_0>0$ sufficiently small in terms of $k,\beta$.
In the opposite direction a single null $(r+1)$-space
already forces exponential growth of the normalized moments
above the threshold, as in Proposition 6.11 of the same preprint.
The [follow-up](../factorial-window/) analyzes the finer window
at $\beta=k-1$. Both papers exclude the bilinear case $k=2$.

The moment problem is different from the
[total variation problem](../exterior-sieve/): whole families of
planes of tiny probability can dominate high moments. The proof
counts tuples by exterior rank, with separate arguments for
dispersed dependencies, local clusters and very small defects.

**Two finite bounds.** For a family of $N$ distinct $r$-planes
spanning $w$ dimensions whose $k$-th exterior powers jointly span
$D$ dimensions, $h=k-1$, $C=\binom rk$,

$$
\log_q N\le\log_q(w/r)+\frac{r+2h}{hC}(rD-wC).
$$

For a space $L$ of bivectors, suppose projection modulo every
subspace $S$ loses at most $2A\dim S$ dimensions of $L$, and
$\dim L\le Ay$ with $A,y$ positive integers. Then

$$
\log_q\#\{f\in L:\operatorname{rank} f=d\}\le (A+128y)d
$$

for each nonempty layer, **independently of the ambient dimension**.
A second restriction to the orthogonal complement of a radical
saves the factor two. In the counting step one pays for a newly
revealed support direction only once, even if it occurs in many summands.

**Lean scope.** The companion library proves the
[exterior family inequality](../../formal/FactorialThreshold/Sharp.lean),
the [finite witness estimate](../../formal/FactorialThreshold/Witness.lean),
the [rank-layer bound](../../formal/FactorialThreshold/CapBound.lean),
[bounded-rank compression](../../formal/FactorialThreshold/Compression.lean)
and the [scalar margin](../../formal/FactorialThreshold/Scalar.lean).
The first three use dual spaces: dimension on the primal side is
codimension on the dual, and quotients become restrictions.
The probabilistic projection argument, asymptotic estimates and
tuple counts proving the factorial moment theorem are manuscript
arguments, not an end-to-end Lean proof.
