<!-- 66 entropy -->
# Exact overlaps for nonhomogeneous diagonal measures and products of similarities

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/DiagonalOverlap.lean) · [Modules](../../formal/DiagonalOverlap/)

Consider finitely many maps $x_i\mapsto b_{a,i}+\lambda_{a,i}x_i$
on $\mathbb R^d$ with $0<|\lambda_{a,i}|<1$. At each step a
single independent letter $a$, with fixed positive probabilities,
determines **all** the coordinates. The diagonal linear part may
change with each letter.

If every coordinate has no exact overlaps, and no two coordinates
have the same list of **signed** ratios, the dimension of the
coding measure is its Lyapunov dimension capped at $d$. This removes
the homogeneity hypothesis asked about on
[page 4 of Rapaport's paper](https://arxiv.org/pdf/2612.02048#page=4)
and allows equal Lyapunov exponents as well. It also gives the
capped affinity dimension of the attractor under these hypotheses.

More generally, order the coordinates by increasing
$\chi_i=-\mathbb E\log|\lambda_{a,i}|$. Let $R(J)$ be the
entropy rate of the **exact affine compositions** on coordinates
$J$. When the signed lists are pairwise distinct, put $s_0=0$
and

$$
s_k=\min_{J\subseteq\{1,\dots,k\}}
\left(R(J)+\sum_{\substack{i\le k\\i\notin J}}\chi_i\right).
\qquad
\dim\mu=\sum_{k=1}^d\frac{s_k-s_{k-1}}{\chi_k}.
$$

Theorem 1.2 covers identical signed lists too: minimize over
invariant product subspaces instead of coordinate subsets. It
works for simultaneous products of real similarities, assuming
the random linear products have entropy $o(n)$ at length $n$.
This condition is automatic for diagonal maps. These are almost
sure local dimension results, not assertions of absolute
continuity.

The proof follows old blocks of the random history backwards.
It controls their unresolved variance along **every** possible
path of scales, rather than comparing an eccentric rectangle to
a cube. A disjoint sample of these blocks provides a perturbation
at the present scale. The argument combines the threshold method of
[Kittle and Kogler](https://arxiv.org/abs/2610.10511) with ideas
from our [earlier](../padic-overlap/) [work](../real-overlap/).

**Lean scope.** [Packet](../../formal/DiagonalOverlap/Packet.lean)
proves the finite selection estimate of §5, from pathwise bounds
on independent replacement tests to a positive probability of
selecting total variance in $[1,2]$ on one shared history. It
allows bands with different block lengths. The sampling law and
within-band disjointness are proved explicitly; between bands
one uses disjoint underlying ranges.
[Saturation](../../formal/DiagonalOverlap/Saturation.lean)
proves the order-theoretic reduction from a saturated extension
criterion to the minimum formula.
[Diagonal](../../formal/DiagonalOverlap/Diagonal.lean)
proves the invariant-coordinate lemma over any field.
The analytic inputs, the rectangular variance estimate and its
application to the coding, the limits and the dimension statements
are manuscript proofs, not end-to-end formalizations.
