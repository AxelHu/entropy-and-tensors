<!-- 51 laws -->
# The factorial window for random alternating tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/NullWindow.lean) · [Modules](../../formal/NullWindow/)

For a uniform map $\Theta:\Lambda^k\mathbb F_q^n\to\mathbb F_q^m$,
let $X$ count the $r$-planes that are null in degree $k$ and let
$\mu=\mathbb E X$. Write $c=n-r=m\binom rk/r$, an integer.
Fix $k\ge3$ and let $r$ grow, with $\log_q m=o(r)$.

The [subcritical estimate](../factorial-threshold/) locates the
threshold up to a constant-factor slack. **Here we work inside
the full transition window** $t\sim(k-1)c/r$ and identify which
tuples of distinct sites account for the falling factorial moment.
Write $G(N,s)$ for the number of $s$-planes in dimension $N$ and

$$
B_a=G(n,r+a)\,q^{-m\binom{r+a}{k}}G(r+a,a)^t .
$$

Up to relative error tending to zero,

$$
\mathbb E (X)_t\sim\mu^t+B_j+B_{j+1}
$$

where $1\le j<c$ maximizes $B_j B_{j+1}$. The first term
comes from tuples in direct sum **in degree $k$**, not necessarily
in degree one. Each other term counts one null ambient space and
all the sites sampled inside it. Almost all of this contribution
comes from tuples which span the whole exterior power of their
ambient space. For $k=3$ and fixed $q,m$, the first crossover is at

$$
mr/3+1+(m/3)\log_q\prod_{i\ge2}(1-q^{-i})^{-1}+O(1/r).
$$

The location is real; only integer $t$ are sampled. This result
does not cover bilinear maps or orders a fixed factor above
the threshold.

**Lean scope.** Formalized here are finite estimates, not the
end-to-end asymptotic theorem. In order of use:

- [Sparse fibres](../../formal/NullWindow/Sparse.lean) and
  [dense fibres](../../formal/NullWindow/FibrePair.lean) supply
  complementary rank gains for the pressure argument.
- [Localization](../../formal/NullWindow/Localize.lean) and
  [width charging](../../formal/NullWindow/Width.lean) bound
  local extensions and mixed contributions.
- The [packet rank bound](../../formal/NullWindow/Defect.lean)
  and [weighted defect inequality](../../formal/NullWindow/Deficient.lean)
  also handle extra sites chosen after seeing the packets.
- [Gaussian counts](../../formal/NullWindow/Gauss.lean) give the
  correct normalization for the [phase gap](../../formal/NullWindow/Phase.lean)
  and the [finite two-width bound](../../formal/NullWindow/Peaks.lean).
  For every $c\ge2$ the sum of the omitted $B_a$ is at most
  $c\,q^{-1-\lfloor m\binom r{k-2}/2\rfloor}(B_j+B_{j+1})$.

The global count including the large-rank endpoint, the assembly
of the witness argument, and the limiting estimates are in the
manuscript. The exterior arguments in Lean use the dual-space
convention of [the previous paper](../factorial-threshold/).
