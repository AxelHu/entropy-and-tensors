<!-- 53 laws -->
# How many planes fit an exterior rank budget?

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ExteriorEntropy.lean) · [Modules](../../formal/ExteriorEntropy/)

Take any family of $N$ distinct $r$-planes over any finite field
$\mathbb F_q$. Let $D$ be the dimension spanned by their $k$-th
exterior powers, $w$ the ordinary span dimension, and $C=\binom rk$.
For fixed $k\ge2$, as $r$ grows, writing $s=r^{-2}\log_q N$,
the excess exterior rank satisfies

$$
D/C-1\ \ge\ (1-o_k(1))\min\{(1+s)^k-1,\;krs\}.
$$

The family can sit in arbitrarily high dimension. Both branches
are sharp when $\log_q N/r$ tends to infinity: pack the sites
inside a small common ambient space, or let just one direction
vary over a much larger space. The exchange occurs at
$\log_q N\sim k^{1/(k-1)}r^{2+1/(k-1)}$.

There is also a uniform interpolation for $0\le\lambda\le1$.
Subtract $\lambda(w/r-1)$ on the left, replace $s$ by
$r^{-2}\log_q(N/(w/r)^\lambda)$ on the right, and replace the
two branches by $(1+s)^k-1-\lambda s$ and $(k-\lambda)rs$.
At $\lambda=1$ any direct sum of sites has zero cost, so a
correction for ordinary width inside the logarithm is necessary.

**Lean scope.** The uniform lower bound itself is formalized,
including the limiting quantifiers, in
[exterior_entropy](../../formal/ExteriorEntropy/Asymptotic.lean).
Sites are represented by annihilators of codimension $r$, so
their exterior powers become spaces of alternating forms.
The proof uses:

- [Localization](../../formal/ExteriorEntropy/Ambient.lean) to
  reduce the ambient dimension at controlled cost.
- [Individual projections](../../formal/ExteriorEntropy/Purchase.lean)
  and [long batches](../../formal/ExteriorEntropy/Batch.lean) with
  [incidence cutoffs](../../formal/ExteriorEntropy/Dichotomy.lean).
- [The secant bound](../../formal/ExteriorEntropy/Gradient.lean)
  and [the finite inequality](../../formal/ExteriorEntropy/Finite.lean)
  with explicit integer reserves, followed by the
  [uniform estimate](../../formal/ExteriorEntropy/Uniform.lean).

The sharpness constructions, explicit simplification of the error
rate, and bounded-witness extension in §4 are manuscript arguments.
The rank and width step for that extension is formalized as
[witness_bill](../../formal/ExteriorEntropy/Purchase.lean).
