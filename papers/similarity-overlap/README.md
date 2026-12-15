<!-- 72 entropy -->
# Exact overlaps for self-similar measures in Euclidean space

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SimilarityOverlap.lean) · [Audit](Audit.lean)

**Preprint.** This library verifies the finite test-to-entropy
argument and a scale-counting bound. A separate
[finite-word proof](../similarity-dimension/) verifies the measure
dimension theorem end to end in Lean. The [companion on slices](../similarity-slices/) gives an
end-to-end Lean proof of the set corollary.

## Formula

Take a finite family of contracting similarities
$f_a(x)=b_a+r_aU_a x$, $0<r_a<1$, with orthogonal $U_a$ and positive
probabilities $p_a$. Delete unused letters and work in the affine
span $E$ of the attractor. Put $\chi=-\sum_a p_a\log r_a$.
For each linear subspace $V$ invariant under the rotations, let $h_V$
be the Shannon entropy rate of the **exact affine maps** induced on
$E/V$ by independent random words. Words inducing the very same map
on this quotient are one outcome. The formula is

$$
\dim\mu=\min_V\left(\dim V+\frac{h_V}{\chi}\right).
$$

In particular, for an irreducible rotation action in positive
dimension the answer is $\min(\dim E,h_0/\chi)$. No arithmetic
separation condition or upper bound on the entropy rate of the
orthogonal products is imposed. Working in the affine span matters:
a common fixed point can give a point mass even when random rotations
carry positive entropy.

Corollary 1.2 gives the alternatives of
[Hochman's Conjecture 1.3](https://arxiv.org/pdf/1503.09043#page=6).
For an affinely irreducible system with no exact overlap, a dimension
drop of the attractor forces a full-dimensional slice along a
nonzero proper invariant subspace. The passage to slices uses
Hochman's Theorem 6.13. Full dimension is not a claim of positive
Lebesgue measure or absolute continuity. The
[affine result with zero linear entropy](../affine-overlap/) is a
different statement: here the linear parts have to be similarities.

## Why the rotation matters

The finer grids on exact map parameters can have very small total
pair disagreement but high entropy: an outcome of probability $q$
can cost $q\log(1/q)$ bits while contributing only order $q$ to
disagreement. Simply giving all rotations away can also cost a
positive rate.

The proof uses a short random word between the map and a fresh
coding tail. Holding its scalar fixed, the rotation moves a wrong
candidate along a short arc. At half the target resolution the arc
can be replaced by a line segment; a uniform bound on transverse
projections controls the remaining uncertainty. This supplies tests
for short lists of candidates. The same observation pays for these
tests at every depth. Overlapping test windows are counted using a
disjoint interval selection, not by charging a new observation at
every scale.

## Formal scope and normalization

In namespace `SimilarityOverlap`, the following are Lean proofs:

- [Scales.occupied_bound](../../formal/SimilarityOverlap/Annuli.lean)
  bounds the number of occupied dyadic annuli for representatives
  obtained by applying an additive real evaluation to bounded
  integer arrays. [Dissociation](../../formal/SimilarityOverlap/Dissociation.lean)
  and [ScaleCount](../../formal/SimilarityOverlap/ScaleCount.lean)
  prove the injective subset-sum and box counts. The encoding of
  the given similarities as polynomial arrays is in §4 of the paper.
- [Tree.tests_of_lists](../../formal/SimilarityOverlap/Candidates.lean)
  restricts the alternatives to a list whose length is controlled
  by a probability cutoff. [Tree.Tests.detect](../../formal/SimilarityOverlap/FalseTest.lean)
  proves an information gain from the union test.
  [PathCover](../../formal/SimilarityOverlap/PathCover.lean),
  [Marks](../../formal/SimilarityOverlap/Marks.lean) and
  [Reserve](../../formal/SimilarityOverlap/Reserve.lean) account
  separately for long runs with too many descendants under the
  true child and under its parent.
- [Schedule.charge](../../formal/SimilarityOverlap/Charge.lean)
  gives the explicit entropy budget for a predictable choice of
  lookahead after each child.
  [Band.finiteCharge](../../formal/SimilarityOverlap/FiniteCharge.lean)
  includes both probability cutoffs; [Band.total](../../formal/SimilarityOverlap/Total.lean)
  gives the final entropy bound after averaging the schedules,
  with the untested entropy left explicit.
  [Calibration](../../formal/SimilarityOverlap/Calibration.lean)
  proves existence of admissible numerical parameters.

This is a finite statement for full-support probability spaces,
bounded branching and one observation per schedule. The hypotheses
include tests for short lists in each parent, with specified true
and false probabilities outside a close-pair relation. The averaged
theorem also requires exponential decay of the close-pair term.
These hypotheses are **not** consequences of an arbitrary tree:
the geometric proofs in §§2–6 supply them in the application.
The remaining entropy estimates, passage to limits, invariant-space
reduction, and cited results on exact dimensionality, dimension
conservation and compact Lie groups are manuscript arguments in
this paper. The [separate proof](../similarity-dimension/) uses
different methods for the measure theorem.

To compare with §7, use natural logs in Lean, $\delta=\ln 2$,
$a=2A$, $t=\kappa\ln 2/32$ and $u=\ln 2/(4a)$, with $A$ the
paper's lookahead multiplier. For a child of probability $q$, the
lookahead is $a\lceil-\ln(q)/\delta\rceil$ **steps**, twice the
paper's $L$ levels. This gives list size $2^{\kappa L}$ and false
bound $2^{-2\kappa L}$. The Lean moment parameter named $A$ is
separate from this multiplier. The running cost is the probability
of disagreement with an independent draw in the parent, between
$p_i$ and $2p_i$ in the paper's notation.

For a fixed word length the tree can stop after every distinct map
has separated, appending trivial answers as needed for lookahead.
Only a finite vector of test outcomes is needed as the observation;
its information is bounded by that of the original observation.
Zero-mass atoms can be deleted. Random shifted grids on a finite
set have only finitely many partition patterns. On exceptional
schedules one can leave all entropy untested.

## Reproduce the checks

From the repository root, with the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build SimilarityOverlap
lake env lean -t0 -DwarningAsError=true papers/similarity-overlap/Audit.lean
lake env leanchecker --fresh -v SimilarityOverlap
```

The audit is not imported by the proof. It traverses every declaration
in the 42 local modules in the import closure: 25 here, including
the entry module, and 17 earlier ones. It rejects unsafe declarations,
local axioms and any transitive axiom other than `propext`,
`Classical.choice` or `Quot.sound`. It prints individual reports
for 18 entry points. A fresh kernel replay checks proof terms, not
whether the displayed mathematical result has been formalized.
