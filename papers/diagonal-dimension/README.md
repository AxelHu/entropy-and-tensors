<!-- 70 entropy -->
# A finite-scale proof of the diagonal dimension formula

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/DiagonalDimension.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

This is an **end-to-end Lean proof** of the diagonal measure formula
in [Theorem 1.1 of the earlier paper](../diagonal-overlap/). The
proof here takes a different route. It uses finite words until the
final passage to the measure. No quantitative separation, arithmetic
assumption, or common linear part is needed.

## The measure question

Let $f_a(x)_i=b_{a,i}+r_{a,i}x_i$ with $0<|r_{a,i}|<1$. A letter
$a$ is drawn with probabilities $p_a$ and is used in all coordinates.
Let $\mu=\sum_a p_a(f_a)_*\mu$. If

1. in each coordinate, distinct words give distinct scalar affine maps, and
2. the exponents $\chi_i=-\sum_a p_a\log|r_{a,i}|$ are distinct,

then $\mu$ has dimension $\min(d,\dim_L)$, where $\dim_L$ is its
Lyapunov dimension. This drops the homogeneity assumption in
[Rapaport, Theorem 1.2, p. 4](https://arxiv.org/pdf/2612.02048#page=4).
It is a statement about the given probability measure, not just
about the dimension of its support.

[Statement.lean](Statement.lean) gives the corollary in standard Lean
and Mathlib notation. It takes **any** probability vector (zero
weights allowed), a probability measure and the fixed-point equation.
It states injectivity on all finite words using lists of letters and
actual functions $\mathbb R\to\mathbb R$. The coordinates are
numbered in increasing order of $\chi_i$. The conclusions are the
almost sure limit for **closed Euclidean balls** and the least
Hausdorff dimension of a full-measure Borel set. The Hausdorff
dimension uses Mathlib's usual maximum metric on a finite product,
bi-Lipschitz equivalent to the Euclidean one.

## The formula with exact overlaps

On the positive support, assume the **signed** ratio lists separate
coordinates: if $i\ne j$, some letter has $r_{a,i}\ne r_{a,j}$.
Ties in the exponents are allowed. Order them nondecreasingly.
For $S\subseteq\{1,\ldots,d\}$ let $R(S)$ be the Shannon entropy rate
of the random affine maps restricted to $S$, with the first letter
outermost. Set $s_0=0$ and

$$
s_k = \min_{T\subseteq\{1,\ldots,k\}}
       \left(R(T)+\sum_{\substack{i\le k\\i\notin T}}\chi_i\right).
\qquad
\dim\mu=\sum_{k=1}^d\frac{s_k-s_{k-1}}{\chi_k}.
$$

In this formula words inducing the same map contribute to **one**
outcome. In the no-overlap case it suffices to assume injectivity
at each common length in each coordinate; then
$s_k=\min\{H(p),\chi_1+\cdots+\chi_k\}$.
Natural logs are used in the proof, with no effect on dimension.

## Reading the proof

- [Growth](../../formal/DiagonalDimension/Growth.lean) tests small
  independent perturbations using copies at finitely many inverse
  word scales. A rectangular Fourier estimate works even for very
  different scale lengths.
- [Credit](../../formal/DiagonalDimension/Credit.lean),
  [Schedule](../../formal/DiagonalDimension/Schedule.lean) and
  [PacketFee](../../formal/DiagonalDimension/PacketFee.lean) obtain
  such perturbations from a finite history, with a variance estimate
  uniform over all paths of scales.
- [ProjectionRate](../../formal/DiagonalDimension/ProjectionRate.lean)
  proves the minimum formula for natural rectangular grid entropy.
  [FiniteDimensions](../../formal/DiagonalDimension/FiniteDimensions.lean)
  compares typical prefix mass and covering counts at a common radius.
- [SelfAffine](../../formal/DiagonalDimension/SelfAffine.lean),
  [FixedPoint](../../formal/DiagonalDimension/FixedPoint.lean) and
  [Uniqueness](../../formal/DiagonalDimension/Uniqueness.lean)
  construct the actual coding measure and characterize it by its
  fixed-point equation.
- [Diagonal](../../formal/DiagonalDimension/Diagonal.lean) gives
  §1's exact-map formula and the almost sure limit for open
  maximum-norm balls. [Euclidean](../../formal/DiagonalDimension/Euclidean.lean)
  and [HausdorffDimension](../../formal/DiagonalDimension/HausdorffDimension.lean)
  prove the closed-ball and Hausdorff versions.
  [Rapaport](../../formal/DiagonalDimension/Rapaport.lean) gives the
  fixed-point corollary, including the zero-weight reduction.

The scope is the signed-list theorem, not the more general
[product-of-similarities theorem](../diagonal-overlap/) or the
[nondiagonal formula](../affine-overlap/). Full dimension does not
assert absolute continuity.

## Reproduce the checks

From the repository root, using its pinned toolchain and dependencies:

```sh
lake exe cache get
lake build DiagonalDimension
lake env lean -t0 -DwarningAsError=true papers/diagonal-dimension/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/diagonal-dimension/Audit.lean
lake env leanchecker --fresh -v DiagonalDimension
```

Neither the statement wrapper nor the audit is imported by the proof.
The audit checks every declaration in the 200 local modules of the
import closure, including private helpers: 157 modules in this library
and 43 imported from four earlier libraries. It rejects local axioms,
unsafe declarations and any transitive axiom except
`propext`, `Classical.choice` and `Quot.sound`. It also prints the
individual axiom reports for 22 entry points. The last command
replays the target with its imports in a fresh Lean kernel. This
is a separate replay of proof terms, not a second proof assistant
or a check of the correspondence between prose and formal statements.
