<!-- 74 entropy -->
# A finite-word proof of the similarity dimension formula

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SimilarityDimension.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

This is an **end-to-end Lean proof** of the measure theorem in
[Exact overlaps for self-similar measures in Euclidean space](../similarity-overlap/).
It includes the rotation and precision estimates, attainment of the
minimum, the probability fixed point, the almost sure local dimension
and the Hausdorff dimension conclusion. Neither separation nor a bound
on the entropy of the rotations is assumed.

## The theorem

In a finite-dimensional real inner product space let
$f_a(x)=b_a+r_a U_a x$, with $0<r_a<1$ and $U_a$ orthogonal.
The alphabet is finite. Take strictly positive probabilities $p_a$
summing to one, and work in the affine span of the system. In other
words, the similarities preserve no proper nonempty affine subspace.
Let $\mu$ be any Borel probability satisfying
$\mu=\sum_a p_a(f_a)_*\mu$ and let $\chi=-\sum_a p_a\log r_a$.

For an invariant linear subspace $V$ write $f_w^V$ for the map of
the quotient induced by a word $w$ (first letter outermost).
For an iid $n$-word $W_n$ with letter law $p$, put
$h_V=\lim_n H(f_{W_n}^V)/n$. Then

$$
       \dim\mu=\min_{V\ \mathrm{invariant}}\left(\dim V+\frac{h_V}{\chi}\right).
$$

The entropy is discrete. Two words are identified precisely when
$f_v(x)-f_w(x)\in V$ for **every** $x$. The minimum is attained.
Almost surely the local dimension in open balls exists and has this
value. Every set of positive outer measure has at least this Hausdorff
dimension; some full-measure Borel set has exactly this dimension.

[Statement.lean](Statement.lean) states all of this in standard Lean
and Mathlib notation. The earlier paper uses base two; the Lean proof
uses natural logarithms. The ratio is unchanged. In finite dimension
$U_a V\subseteq V$ implies $U_a V=V$, so invariance under each letter
is equivalent to invariance under the closed rotation group.

The theorem concerns the **measure**. It does not assert absolute
continuity at full dimension. The [companion on slices](../similarity-slices/) uses this
library to prove the set alternative end to end in Lean.

## Guide to the formal proof

The PDF links to individual source files. The proof uses finite words
for all entropy and detection estimates. In particular, it does not
call an external theorem on exact dimensionality or assume a spectral
gap for the random rotations.

- [Saturation](../../formal/SimilarityDimension/Saturation.lean),
  [MaximalQuotient](../../formal/SimilarityDimension/MaximalQuotient.lean)
  and [EntropyMinimum](../../formal/SimilarityDimension/EntropyMinimum.lean)
  reduce the formula to systems in which no nonzero invariant kernel
  removes a full dimension per deleted coordinate.
- [Vertical](../../formal/SimilarityDimension/Vertical.lean),
  [NoShift](../../formal/SimilarityDimension/NoShift.lean) and
  [Dispersion](../../formal/SimilarityDimension/Dispersion.lean)
  turn a uniform projection inequality into a bound over all scales.
  The key argument uses a translated finite grid, a soft stopping
  threshold and a first-success exchange.
- [Metered](../../formal/SimilarityDimension/Metered.lean) and
  [Residual](../../formal/SimilarityDimension/Residual.lean) bound the
  entropy still needed for the exact map from the cost of the side
  rotation and the finite information of one observation.
- [Heart](../../formal/SimilarityDimension/Heart.lean),
  [PowerNets](../../formal/SimilarityDimension/PowerNets.lean),
  [Mixing](../../formal/SimilarityDimension/Mixing.lean) and
  [Quiet](../../formal/SimilarityDimension/Quiet.lean)
  construct the invariant splitting and prove the random-word estimate
  while retaining the actual contraction ratio.
- [Focus](../../formal/SimilarityDimension/Focus.lean),
  [Confusion](../../formal/SimilarityDimension/Confusion.lean) and
  [ActiveRead](../../formal/SimilarityDimension/ActiveRead.lean)
  verify the required tests on moving parameters.
- [Sole](../../formal/SimilarityDimension/Sole.lean) proves uniqueness
  among probability fixed points.
  [LowerLocal](../../formal/SimilarityDimension/LowerLocal.lean),
  [UpperLocal](../../formal/SimilarityDimension/UpperLocal.lean)
  and [Dimensions](../../formal/SimilarityDimension/Dimensions.lean)
  pass to almost sure local and Hausdorff dimensions.
  [General](../../formal/SimilarityDimension/General.lean) and
  [Explicit](../../formal/SimilarityDimension/Explicit.lean)
  assemble the theorem and expand the exact-map entropy into finite sums.

## Reproduce the checks

From the repository root with the pinned toolchain and dependencies:

```sh
lake exe cache get
lake build SimilarityDimension
lake env lean -t0 -DwarningAsError=true papers/similarity-dimension/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/similarity-dimension/Audit.lean
lake env leanchecker --fresh -v SimilarityDimension
```

Neither the audit nor the statement wrapper is imported by the proof.
The audit checks all declarations in the 459 local modules of the
import closure, including private helpers: 252 in this library and
207 from six earlier libraries. It rejects local axioms, unsafe
declarations and transitive axioms outside `propext`,
`Classical.choice` and `Quot.sound`. It prints the axiom reports
for 31 entry points. The last command replays the target and its
imports in a fresh Lean kernel. Kernel replay checks proof terms,
not the correspondence between mathematical prose and the
formal statement.
