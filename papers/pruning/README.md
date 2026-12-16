<!-- 109 entropy -->
# A sharp simultaneous restriction theorem for Assouad dimension

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/Pruning.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Start with a Borel set of positive Hausdorff dimension and finitely
or countably many Borel maps to the line. Restrict them all to
**one compact subset** so that the image of map $i$ has Assouad
dimension at most $\alpha_i$, where $0<\alpha_i\le1$.

The best guaranteed fraction of Hausdorff dimension retained,
as a supremum, is

$$
\Gamma=\frac{1}{1+\sum_i(1/\alpha_i-1)}.
$$

For example, two caps of $1/2$ allow retention arbitrarily close
to $1/3$, rather than the $1/4$ obtained by successive restrictions.
For maps into $\mathbb R^{m_i}$ the same formula applies with
image caps $m_i\alpha_i$.

On every source a single family of observations gives the sharp
obstruction for all profiles at once. Even smooth maps on a
positive-measure compact source suffice, with every full image
of upper box dimension zero. We do not assert general attainment
of the supremum by a compact subset.

## Verification

The Lean library proves the finite weighted tree estimates,
including iteration, the deterministic test bound, the simultaneous
second-moment estimate at all integer times, its power conversion
and the finite sparse-labelling lemma. [Statement.lean](Statement.lean)
gives four independent statements in Mathlib notation.
**The passage to measures and the geometric and smooth results
are paper proofs.**

From the repository root:

```sh
lake build Pruning
lake env lean -t0 -DwarningAsError=true papers/pruning/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pruning/Audit.lean
lake env leanchecker --fresh -v Pruning
```

All 36 modules passed a clean build and kernel replay, including a
separate fresh replay. The audit covers 311 local declarations,
including 206 proof constants. Only the three standard Lean axioms
were found.
