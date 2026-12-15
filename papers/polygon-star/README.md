<!-- 89 convex -->
# The sharp planar star ratio at every cardinality

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PolygonStar.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

How much longer can a minimum star get when its center must be one of
the $n$ input points? For **every fixed $n\ge2$** in the Euclidean
plane the sharp answer is

$$
C_n=\frac2n\cot\frac{\pi}{2n}.
$$

This proves [Dumitrescu–Tóth–Xu, Conjecture 1](https://arxiv.org/pdf/0806.4858#page=6).
The upper bound allows coincident sites and compares against **any**
center $y$. With $n\ge3$ and positive total distance from $y$, equality
holds exactly for a regular $n$-gon centered at $y$.

Here each site has unit weight. The [companion paper](../planar-star/)
handles arbitrary positive masses but with a weaker finite bound.
The quantity compares two **stars**, not a spanning tree with a
Steiner tree.

## What turns the asymptotic bound into an exact one?

- For $n$ unit directions with zero sum, we bound the chord energy of
  arbitrary **signed** charges, with an explicit first-moment penalty.
  Charges at consecutive endpoints reproduce every affine function on
  the circle. [Reproduction](../../formal/PolygonStar/Reproduction.lean)
  · [arc estimate](../../formal/PolygonStar/CostArc.lean)
  · [signed inequality](../../formal/PolygonStar/Signed.lean).
- The observer in the radial test is itself a site. Its positive mass
  gives an extra term strong enough to cover the cost of replacing
  $4/\pi$ by $C_n$.
  [Contact matrix](../../formal/PolygonStar/Contact.lean)
  · [local inequality](../../formal/PolygonStar/Observer.lean)
  · [averaging](../../formal/PolygonStar/Accounting.lean).
- At equality, the angular part gives equal gaps. Subtracting the
  smallest radius on every ray forces all radii to agree.
  [Angles](../../formal/PolygonStar/Regularity.lean)
  · [radii](../../formal/PolygonStar/Concentric.lean)
  · [metric characterization](../../formal/PolygonStar/Equality.lean).

## Verification

The bound, sharpness for distinct points, equality characterization and
signed chord theorem are formalized end to end. The two polynomial
positivity tests use `decide +kernel`, including the coefficient bounds
and the proof that the packed integer test certifies the signs. The
coefficient counts in the tables and the introductory Taylor expansion
are explanatory, not proof inputs.

With the pinned Lean 4.29.0 environment, run from the repository root:

```sh
lake build PolygonStar
lake env lean -t0 -DwarningAsError=true papers/polygon-star/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/polygon-star/Audit.lean
lake env leanchecker --fresh -v PolygonStar
```

The two standalone files are not imported by the proofs. The audit
traverses **121** local modules: **43** for this paper, 57 from
[PlanarStar](../planar-star/) and 21 from [StarRatio](../star-ratio/).
It rejects unsafe declarations, local axioms and dependencies on axioms
other than `propext`, `Classical.choice` and `Quot.sound`. The packed
determinant checks use several GiB of RAM. A fresh kernel replay includes
the imported mathlib declarations and can take considerably longer than
a warm build.
