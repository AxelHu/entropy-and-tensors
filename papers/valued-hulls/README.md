<!-- 48 convex -->
# Four problems on non-Archimedean convexity

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ValuedHulls.lean) · [Modules](../../formal/ValuedHulls/)

We address [Chernikov and Mennen, §5.1](https://arxiv.org/pdf/2109.04591#page=24)
for convex combinations over the valuation ring of an arbitrary
valued field. These results are **not** about convex combinations
with nonnegative real coefficients.

* **5.2, fractional Helly.** On arbitrary traces, the optimal
  uniform fraction is 1 − (1 − α)^(1/(d+1)), with the usual
  convention that the number of sets is at least d+1. The finite
  count uses only breadth on nonempty intersections.
* **5.3, Dutch cheese.** On (r−1)(d+1)+1 points in dimension d ≥ 1
  there are at least **r·((r−1)!)^d** unordered Tverberg partitions.
  At least r different singleton choices each contribute at least
  ((r−1)!)^d partitions. We do not claim the total count is sharp.
* **5.5, colourful Tverberg.** With d+1 colours,
  (r−2)(d+1)+2 points per colour suffice for r disjoint rainbow
  transversals with a common point in their hulls.
* **5.6, second selection.** From any α fraction of the
  (d+1)-subsets, some input point hits at least an α²/(2d)
  fraction of all (d+1)-subsets via their selected hulls.
  The exponent 2 is optimal even over the 2-adic numbers.

**Formal scope.** Lean proves the [sharp finite fractional
bound](../../formal/ValuedHulls/Redundant.lean), the [singleton
count](../../formal/ValuedHulls/DutchCheese.lean) and [factor r](../../formal/ValuedHulls/RootCount.lean),
[rainbow absorption](../../formal/ValuedHulls/Rainbow.lean) and
[colourful packing](../../formal/ValuedHulls/Colourful.lean),
the [load estimates](../../formal/ValuedHulls/Rich.lean) and
[quadratic selection bound](../../formal/ValuedHulls/Selection.lean).
Sharpness examples, the conversion to the real-valued fractional
Helly function and the tensor extension to arbitrary colour
profiles are manuscript arguments.
