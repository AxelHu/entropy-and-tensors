<!-- 82 entropy -->
# Affine images in weakly separated self-similar sets

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/WeakEmbeddings.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

**When does an affine inclusion force the contraction ratios to match?**
Let $Y$ be a compact self-similar set with weak separation.
The following conditions are equivalent:

1. $Y$ contains no nondegenerate line segment.
2. For every self-similar set $X$ and every affine map $f$ with
   $f(X)\subset Y$ and $|f(X)|>1$, each source ratio $\alpha_i$
   has a positive integral power equal to the ratio of a nonempty
   target word.

Thus for each $i$ there are $n>0$ and $v=j_1\ldots j_k$, $k>0$, with

$$
\alpha_i^n=\beta_{j_1}\cdots\beta_{j_k}.
$$

Equivalently, $\log\alpha_i$ is a **nonnegative rational combination**
of the target log ratios. The source and target are given by finite
systems of contracting similarities on finite-dimensional real normed
spaces. No separation condition is imposed on the source. Even a
singular affine map is allowed. For the converse, testing only
two similarities of the real line suffices.

The proof uses bounded clustering: at the first crossing of each
scale $r$, a ball of radius $r$ meets only a bounded number of **distinct
cylinder maps**, not necessarily a bounded number of words. Exact
overlaps are allowed. Either weak separation or the open set condition
implies this hypothesis.

This extends the [strong separation result](../affine-embeddings/README.md)
and proves the conclusion of [Feng–Huang–Rao, Conjecture 1.2](https://arxiv.org/pdf/1406.5318#page=3)
for weakly separated, totally disconnected targets. It **does not**
settle the conjecture for all totally disconnected targets.

## What has been formally proved?

[Statement.lean](Statement.lean) gives both directions of the main theorem
with no project-specific definitions in either statement. The forward
direction accepts any one of three explicit hypotheses: weak separation
via a finite set of tests, the open set condition, or bounded clustering.
Maps are compared on the entire target space. The finite tests say that a basic pointwise neighborhood of the identity
excludes every nonidentity relative map: multiplying a test distance
by the first word's ratio removes its inverse. The converse constructs
a counterexample on any segment, for any finite list of target ratios.

The Lean proof is end to end. It uses finite counting instead of
the stationary limit in the main text. The appendix explains this
difference. The independent argument in Sections 3–8, the applications
to intersections in Section 9, and the external Assouad dimension
criterion are not claims of formalization.

- [Cuts and probes](../../formal/WeakEmbeddings/Identification.lean),
  [weak separation](../../formal/WeakEmbeddings/Weak.lean) and
  [open sets](../../formal/WeakEmbeddings/Open.lean) give clustering.
  The [raw forms](../../formal/WeakEmbeddings/Raw.lean) also include the
  implication from total disconnectedness to absence of segments.
- [Approximate arithmetic progressions](../../formal/WeakEmbeddings/Porous.lean)
  supply the hypothesis for the [simultaneous sumset estimate](../additive-growth/README.md).
- [Overlapping cylinders](../../formal/WeakEmbeddings/Reader.lean) are read
  by distinct maps. [Two gaps](../../formal/WeakEmbeddings/Gaps.lean)
  and [conditional probabilities](../../formal/WeakEmbeddings/Spot.lean)
  enter the [choice of memory depths](../../formal/WeakEmbeddings/Selection.lean).
- [Rare coincidences](../../formal/WeakEmbeddings/Separation.lean),
  [distinguishable word classes](../../formal/WeakEmbeddings/Jump.lean)
  and a [sum over delays](../../formal/WeakEmbeddings/Harvest.lean)
  produce many simultaneous translations.
- [Terminal information](../../formal/WeakEmbeddings/Sweep.lean)
  competes for space with [joint substitutions](../../formal/WeakEmbeddings/Joint.lean)
  in [the same family of affine maps](../../formal/WeakEmbeddings/Realize.lean).
  The [rate increase](../../formal/WeakEmbeddings/Growth.lean) contradicts
  a uniform packing bound in the absence of an exact match.
- [All source ratios](../../formal/WeakEmbeddings/Embedding.lean),
  [the converse](../../formal/WeakEmbeddings/Converse.lean)
  and the [binary test](../../formal/WeakEmbeddings/Characterization.lean)
  finish the characterization.

## Reproduce the checks

```sh
lake exe cache get
lake build WeakEmbeddings
lake env lean -t0 -DwarningAsError=true papers/weak-embeddings/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/weak-embeddings/Audit.lean
lake env leanchecker --fresh -v WeakEmbeddings
```

The standalone audit checks all declarations, including private ones,
in 182 local modules (94 here, 65 in AffineEmbeddings, 23 in
AdditiveGrowth). It rejects unsafe declarations, local axioms and
transitive dependencies on axioms other than `propext`, `Classical.choice`
and `Quot.sound`. It also prints the axiom reports for 29 entry points.
Neither the statement file nor the audit is an import of the proof.
