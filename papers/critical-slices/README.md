<!-- 77 entropy -->
# A principal ideal of critical projections of self-similar sets

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CriticalSlices.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Projecting along a $k$-dimensional linear space can cost at most $k$
dimensions. **Which projections can attain that loss after deleting
countably many sets of strictly smaller dimension?** They are exactly
the subspaces of one invariant space. The tested directions need not
themselves be invariant.

Let $X$ be the attractor of an affinely irreducible finite system
of contracting similarities on $\mathbb R^d$ with no exact overlaps.
Assume $D=\dim_H X<\min(d,s)$, where $s$ is the similarity exponent.
Call $Y\subseteq X$ a carrier if countably many sets of Hausdorff
dimension strictly below $D$ cover $X\setminus Y$. Write $\pi_W$
for orthogonal projection onto $W^\perp$.

There are a unique nonzero proper invariant space $V$ and a gap
$\eta>0$ such that:

- One carrier $Y_*$ has $\dim_H \pi_W Y_*=D-\dim W$ for **all** $W\le V$.
- For **every** $W\not\le V$ and **every** carrier $Y$,
  $\dim_H\pi_W Y\ge D-\dim W+\eta$.
- The same $V$ supports the [compact core of full slices](../fixed-slices/),
  and $Y_*$ can include every point of $X$ on a full $V$-slice.

A [common direction](../../formal/CriticalSlices/Lock.lean) for
near-maximizing entropy rates gives complementary estimates on sparse
rows of a grid. A [finite rotation choice](../../formal/CriticalSlices/Prune.lean)
then converts estimates on invariant spaces to estimates on lines.
The resulting [tree](../../formal/CriticalSlices/Adaptive.lean) has a
measure witnessing the gap even after every allowed deletion.

## Scope and checks

The main theorem is proved end to end in Lean. The
[standalone statement](Statement.lean) uses ordinary mathlib notions
and the [audit](Audit.lean) checks the whole local dependency closure.
Uniqueness follows immediately from the two projection assertions.

Two additional results are **manuscript arguments**:

1. The gap persists for a $C^1$ map if the kernel of the derivative
   at just one point of the attractor is not contained in $V$.
2. For an explicit planar system neither keeping the entire attractor
   nor deleting just one set of strictly smaller dimension suffices.
   The countable union in the definition matters.

```sh
lake exe cache get
lake build CriticalSlices
lake env lean -t0 -DwarningAsError=true papers/critical-slices/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/critical-slices/Audit.lean
lake env leanchecker --fresh -v CriticalSlices
```

The audit covers 585 local modules (48 here and 537 from the
previous proofs), 5,365 declarations and 3,954 proof constants.
It checks for local axioms, unsafe declarations and transitive
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
It also prints the axioms of 27 individual entries.
