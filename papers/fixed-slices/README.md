<!-- 75 entropy -->
# One invariant direction and a compact core of full slices

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/FixedSlices.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Hochman [asks just after Conjecture 1.3](https://arxiv.org/pdf/1503.09043#page=6)
whether the points on full invariant slices can have full dimension
in the attractor. The answer is **yes, for one fixed direction**.
Even a compact part of the attractor of full Hausdorff dimension
can have every nonempty slice in that direction full.

Consider a finite affinely irreducible system of contracting similarities
in real dimension $d$ with attractor $X$, similarity exponent $s$ and
$D=\dim_H X$. Suppose $D<\min(d,s)$ and there are no exact overlaps.
There is a nonzero proper invariant subspace $V$, of dimension $k$,
such that, writing $\pi$ for orthogonal projection along $V$ and

$$G=\{x\in X:\dim_H(X\cap(x+V))=k\},$$

one can choose compact $F\subseteq G$ with

- $\dim_H F=\dim_H G=D$,
- $\dim_H \pi F=\dim_H \pi G=D-k$,
- $\dim_H(F\cap(x+V))=k$ for **every** $x\in F$.

Neither positive volume in the slices nor this property at every
point of $X$ is asserted. The parameter set in the second equality
is the projection of the good points, not of the entire attractor.

[A subsequent criterion](../critical-slices/) singles out a canonical
choice of this direction by testing projections of the attractor
after deleting countably many sets of strictly smaller dimension.

## Why one direction is possible

An [almost sure statement for a single law](../similarity-slices/)
does not imply a full-dimensional set of points: the law itself could
have smaller dimension. Instead, mix long blocks of near-optimal laws.
Use [projected cell entropy](../../formal/FixedSlices/Read.lean)
to compare different directions without requiring continuity of exact
word coincidences. A [rank argument](../../formal/FixedSlices/Kernel.lean)
fixes one subspace. Only then switch back to exact quotient maps.

[Simultaneous extraction](../../formal/FixedSlices/Abundant.lean)
finds many separated words, each with many companions having the
same exact quotient map. Combining these packs at a
[slowly varying pace](../../formal/FixedSlices/Pace.lean) constructs
the compact set. A [weighted covering argument](../../formal/FixedSlices/Weighted.lean)
also bounds the whole parameter set.

## Formal scope and reproduction

The stronger trichotomy is proved end to end in Lean, using the
[finite-word Bernoulli formula](../similarity-dimension/).
[Statement.lean](Statement.lean) states the result with ordinary
mathlib notions only. It and [Audit.lean](Audit.lean) are independent
checks, not inputs to the proof.

```sh
lake exe cache get
lake build FixedSlices
lake env lean -t0 -DwarningAsError=true papers/fixed-slices/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/fixed-slices/Audit.lean
lake env leanchecker --fresh -v FixedSlices
```

The audit includes 537 local modules (53 here and 484 from the
previous proofs), 5,134 declarations and 3,802 proof constants.
It checks for local axioms, unsafe declarations and transitive
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
It also reports the axioms of 21 individual entries.
