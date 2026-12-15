<!-- 84 entropy -->
# Projections of non-homogeneous products

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Finite Lean theorem](../../formal/ClockProjections.lean) · [Standalone statements](Statement.lean) · [Audit](Audit.lean)

**How large can a projection be when the contraction scales differ?**
The inputs are independent self-similar measures. Each factor lives on
a line (signs allowed) or a complex plane (direct similarities), with
arbitrary translations, ratios and overlaps. The map $F$ can be any real
linear map, or a $C^1$ map whose derivative has constant rank $r(S)$
on each group $S$ of input factors throughout a neighbourhood.

For $1\le q\le\infty$, the paper proves

$$
D_q(F_*\mu)=\min_{S}\left(r(S)+\sum_{i\notin S}D_q(\mu_i)\right).
$$

The hypothesis **(F)** separates multipliers at a polynomial rate
along a subsequence. The subsequence can depend both on the pair
of coordinates and on the limiting letter frequencies. Complex
coordinates and their conjugates count as separate slots.
Section 10 gives a two-factor example where this works but no
single subsequence works for all frequencies. With bounded
clustering of distinct cylinder maps, there is a corresponding
upper box bound for every fibre, uniform also for thickened fibres.

At $q=1$ and below, **(I)** suffices: for each pair find one pair
of words whose multipliers have no equal positive powers. For two
slots of one plane the word must be the same. No separation of
cylinders is required. At $q=0$ the formula above gives both
Hausdorff and box dimension of the image of the product set.

For $0<q<1$ the right side instead requires a **fractional minimum**.
Choose a random subset $S$, write $v_i=\Pr(i\notin S)$ and
$c=q/(1-q)$, and minimize

$$
\mathbb E r(S)+\sum_{i:v_i>0} v_i D_{c/(c+v_i)}(\mu_i).
$$

A distribution supported on a chain suffices. The difference from
the subset formula is strict already for two biased Cantor laws
of ratios $1/3$ and $1/4$.

**Scope.** See [Shmerkin–Usuki, Theorems 1.1 and 1.5, Remark 1.4](https://arxiv.org/abs/2611.00962)
and [Corso–Shmerkin, Theorems 1.15 and 5.4](https://arxiv.org/abs/2409.04608).
The paper does **not** deduce the unrestricted slicing bound from
mere absence of equal ratios of compositions. Section 10 locates
the possible arithmetic obstruction in a proper linear subspace
of the space of drifts.

## Lean coverage

The paper proves the dimension and slicing theorems in ordinary
mathematical prose. **Lean proves the quantitative finite prediction
transport theorem in Appendix A**, not the limiting entropy,
dimension or slicing arguments.

Given complex vectors at a finite set of times and a finite list
of linear forms, a return of the diagonal multipliers can separate a
specified pair of coordinates. The same cut must work simultaneously
for every nearly vanishing form. The theorem bounds the number
of times when no such cut works and selects one common cut on
many times. It allows different return lengths for different steps
of the elimination. The proof has no assumptions of independence,
generic position or symbolic separation.

- [Rows](../../formal/ClockProjections/Rows.lean),
  [Gap](../../formal/ClockProjections/Gap.lean) and
  [Split](../../formal/ClockProjections/Split.lean) give a common
  cut if the transported residuals are small.
- [Repair](../../formal/ClockProjections/Repair.lean) and
  [Pivot](../../formal/ClockProjections/Pivot.lean) eliminate a
  free coordinate if that test fails.
- [Transport](../../formal/ClockProjections/Transport.lean) and
  [Intervals](../../formal/ClockProjections/Intervals.lean)
  give the deterministic exception count.
- [Price](../../formal/ClockProjections/Price.lean) and
  [Selection](../../formal/ClockProjections/Selection.lean)
  give the sum of products in Appendix A and the common cut.

From the repository root:

```sh
lake exe cache get
lake build ClockProjections
lake env lean -t0 -DwarningAsError=true papers/clock-projections/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/clock-projections/Audit.lean
lake env leanchecker --fresh -v ClockProjections
```

The standalone statement file expresses the two conclusions
in standard finite data. The audit checks all 13 local modules
(106 declarations, including 74 proof constants) and prints the
axiom reports for 18 entry points. It rejects unsafe declarations,
local axioms, and dependencies on axioms other than `propext`, `Classical.choice` and `Quot.sound`.
