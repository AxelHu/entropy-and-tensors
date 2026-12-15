<!-- 62 entropy -->
# Exact overlaps and dimensions of p-adic self-similar measures

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PadicOverlap.lean) · [Modules](../../formal/PadicOverlap/)

For any finite family of affine contractions of the p-adic line
and iid letters, the self-similar measure is exact dimensional and

$$
\dim\mu=\min(1,R/\chi).
$$

Here $R$ is the Shannon entropy rate of the **exact compositions**
and $\chi$ is the mean negative log contraction. There is no separation
or algebraicity assumption. In particular distinct words giving
distinct maps suffice for the expected formula, even if some pairs
agree to arbitrarily high precision.

- In $\mathbb Q_p^d$ with **scalar** multipliers, take the minimum
  of $\dim V + R_V/\chi$ over all linear subspaces, computing the
  exact rate after quotienting by $V$. This includes all stationary
  ergodic finite-order Markov inputs.
- For **arbitrary stationary ergodic input**, the same result holds
  if the multipliers are all algebraic or are powers of one base up
  to roots of unity. Translations may still be transcendental.
- For iid letters and a common multiplier the paper computes all
  $L^q$ dimensions. For $1\le q\le\infty$ replace $R_V$ by the
  exact order-$q$ rate. For $0\le q<1$ the formula uses weighted
  flags of quotients. At zero it gives the Hausdorff and box
  dimension of the attractor.
- On the line the below-one formula is the minimum of
  $1-w+wR_{\theta}/\chi$ over $0\le w\le1$, with
  $\theta=q/(q+(1-q)w)$ for $0<q<1$. An example with no coincidences
  has $R_{1/2}/\chi=1.043890\ldots$ but $D_{1/2}=0.917218\ldots$.
- §10 extends the moment formulas to variable powers of a common base
  up to roots of unity, stopping the walk by **precision**. For
  algebraic multipliers the extension holds above and at one; below
  one it is proved under a common sign condition at each place.

The argument compares long blocks with an independent reference,
revealing their digits in **output order**, so that a single
relative entropy budget controls even arbitrarily delayed digits.
The information-loss estimate in §3 was motivated by the real-line
work of [OpenAI](https://github.com/openai/math/tree/main/preprints/The-entropy-rate-dimension-formula-for-self-similar-measures-on-the-line-September-24-2026)
and [Kittle and Kogler](https://arxiv.org/abs/2610.10511).

**Lean scope.** [Loss](../../formal/PadicOverlap/Loss.lean),
[Independent](../../formal/PadicOverlap/Independent.lean) and
[Radix](../../formal/PadicOverlap/Radix.lean) prove the finite
prediction-error estimate, including vector sums with carries.
[Grid](../../formal/PadicOverlap/Grid.lean) counts the shifted
mask hits. [Sparse](../../formal/PadicOverlap/Sparse.lean)
combines independent random schedules, off-mask errors and a common
subset-sum dictionary into the finite obstruction from §6.
The dynamical arguments, asymptotic passage, variational principles
and dimension theorems are manuscript proofs, not Lean claims.
