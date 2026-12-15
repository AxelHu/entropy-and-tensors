<!-- 83 convex -->
# Minimum Steiner stars versus maximum matchings in Euclidean space

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SteinerMatching.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Pair up an even number of points so that the sum $M$ of the pair
distances is as large as possible. How much longer can the shortest
star through all the points be, if we can place its center anywhere?

For every Euclidean dimension $d\ge 3$ and every finite even list
of points (repetitions allowed), the minimum star length $F$ satisfies

$$
M\le F\le\sqrt{\frac{2d}{d+1}}\,M.
$$

- **Equality in the upper bound:** apart from a constant list, precisely
  the vertices of a regular $d$-simplex, each with the same multiplicity.
- **Distinct points:** the constant remains best possible. Take two
  concentric copies of the simplex with radii arbitrarily close.
- **Dimension three:** the ratio is $\sqrt{3/2}$ in the worst case,
  settling the Steiner-star versus matching entry of
  [Fekete and Meijer, Table 1 and §7](https://doi.org/10.1007/s004540010007).
  They proved the corresponding planar value $2/\sqrt{3}$.

This is the **Steiner star** in their terminology. It does not settle
their conjectures comparing an ordinary star, whose center must be
an input point, with a Steiner star.

## Proof and formal scope

The rank of a weighted covariance matrix detects the ambient dimension.
A matching dual supplies the weights, but it also charges odd cuts.
We show that every positive cut price forces a strict loss in the
second-moment estimate. The delicate case is a cut with three sites
on one side. A rational interval argument finishes that case for
even list lengths from 6 to 22.

All three assertions (upper bound, equality classification and
distinct-point sharpness) are proved end to end in Lean 4.29.0.
[Statement.lean](Statement.lean) states them using only mathlib notions.
It sums distances over all labels of a fixed-point-free involution,
so each matching edge is counted twice. Equality is expressed as
the reverse inequality for **every** center and matching. Pair it
with the existential upper bound to obtain equality of the optima.

- [Matching certificate](../../formal/SteinerMatching/Matching.lean):
  an elementary [finite minimization argument](../../formal/SteinerMatching/Linear.lean),
  Tutte's theorem and odd-set contraction, not an assumed matching LP.
- [Exact second moment](../../formal/SteinerMatching/ExactMoment.lean),
  [negative type](../../formal/SteinerMatching/Negative.lean) and
  [balanced forces](../../formal/SteinerMatching/Forces.lean).
- [Rational check](../../formal/SteinerMatching/Dec.lean) and
  [proof of the test](../../formal/SteinerMatching/Triples.lean).
  The kernel evaluates the rational test by reduction. It does not
  depend on an external solver or the table of node counts in the PDF.
- [Upper](../../formal/SteinerMatching/Upper.lean),
  [equality](../../formal/SteinerMatching/Equality.lean),
  [sharpness](../../formal/SteinerMatching/Sharp.lean).

## Verification

From the repository root with the pinned dependencies:

```sh
lake build SteinerMatching
lake env lean -t0 -DwarningAsError=true papers/steiner-matching/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/steiner-matching/Audit.lean
lake env leanchecker --fresh -v SteinerMatching
```

The audit covers all 56 local modules, including private declarations,
and prints separate axiom reports for 28 proof entries. It allows
only `propext`, `Classical.choice` and `Quot.sound`. The statement
and audit files are outside the proof imports.
