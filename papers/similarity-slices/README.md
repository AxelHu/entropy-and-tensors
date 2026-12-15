<!-- 76 entropy -->
# Full slices from exact quotient entropy

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SimilaritySlices.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

This preprint gives an **end-to-end Lean proof** of the trichotomy in
[Hochman, Conjecture 1.3, p. 6](https://arxiv.org/pdf/1503.09043#page=6).
It builds on the [Bernoulli measure formula](../similarity-dimension/).
The new step uses exact labels of finite words to estimate actual
slices, without invoking an external dimension conservation theorem.

## The set statement

Consider a finite affinely irreducible system of contracting similarities
$f_a(x)=b_a+r_aU_a x$ in a $d$-dimensional real inner product space,
with $0<r_a<1$ and $U_a$ orthogonal. Let $X$ be the nonempty compact
attractor and $s$ the unique nonnegative solution of $\sum_a r_a^s=1$.
At least one of the following holds:

1. $\dim_H X=\min(d,s)$.
2. Two distinct words of the same positive length induce exactly
   the same similarity.
3. There is a linear space $V$ with $0<\dim V<d$ preserved by all
   $U_a$ and a point $x\in X$ such that
   $\dim_H(X\cap(x+V))=\dim V$.

If the first two fail, one fixed $V$ works at almost every point for
the self-similar probability with weights $r_a^s$. This probability
need not have dimension $\dim_H X$. No separation, algebraicity or
control of rotation entropy is assumed.

The [full-dimensional refinement](../fixed-slices/) instead finds
one direction working at every point of a compact subset of dimension
$\dim_H X$, even when slices are taken inside that subset.

## The measure statement

Use arbitrary strictly positive Bernoulli weights $p_a$.
For each invariant $V$, let $h_V$ be the discrete entropy rate of
the exact induced maps on $E/V$. Write $\chi=-\sum_a p_a\log r_a$
and $D=\min_V(\dim V+h_V/\chi)$. The preceding paper proves that
$D$ is the measure dimension and that the minimum is attained.
For each such $V$, at almost every $x$ for this probability,

$$
D-h_V/\chi\;\le\;\dim_H(X\cap(x+V))\;\le\;\dim V.
$$

In particular any minimizing $V$ gives equality. Here $X$ may
even be a nonempty compact set mapped into itself by every letter.
The order of the quantifiers matters: the null set may depend on $V$.
The result concerns the set in the fiber, not a choice of conditional law.

## Proof guide

- [Joint](../../formal/SimilaritySlices/Joint.lean) and
  [Hits](../../formal/SimilaritySlices/Hits.lean): all prefixes
  with the same exact label act in the same way on every projected
  event. This bounds the joint mass of a ball and a projected event.
- [HeavyKeys](../../formal/SimilaritySlices/HeavyKeys.lean) and
  [Packets](../../formal/SimilaritySlices/Packets.lean): a small
  deletion makes every retained block label sufficiently likely
  under the original word law.
- [MassSlices](../../formal/SimilaritySlices/MassSlices.lean)
  and [PointSlices](../../formal/SimilaritySlices/PointSlices.lean):
  compare measures on open neighborhoods of fibers. Discarding
  summably little mass on square depths suffices.
- [Slices](../../formal/SimilaritySlices/Slices.lean) gives the
  probability lower bound. [Drop](../../formal/SimilaritySlices/Drop.lean)
  rules out the two trivial minimizing spaces under a drop with no
  collisions. [Hochman](../../formal/SimilaritySlices/Hochman.lean)
  finishes the trichotomy.

## Reproduce the checks

From the repository root with the pinned dependencies:

```sh
lake exe cache get
lake build SimilaritySlices
lake env lean -t0 -DwarningAsError=true papers/similarity-slices/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/similarity-slices/Audit.lean
lake env leanchecker --fresh -v SimilaritySlices
```

[Statement.lean](Statement.lean) uses ordinary Lean and mathlib
objects and spells out all three alternatives. It also states the
existence and uniqueness of the exponent and the invariant slice bounds.
The audit checks 484 local modules: 25 here and 459 from the measure
formula and its dependencies. It checks all declarations, including
private helpers, for local axioms, unsafe declarations and transitive
axioms outside `propext`, `Classical.choice` and `Quot.sound`.
It also prints the axiom reports of 22 entry points. The statement
and audit files are not proof dependencies.
