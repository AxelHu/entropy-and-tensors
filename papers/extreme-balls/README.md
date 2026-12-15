<!-- 58 convex -->
# Extreme points after optimal deletion from a smallest enclosing ball

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ExtremeBalls.lean) · [Modules](../../formal/ExtremeBalls/)

In dimension **8** a smallest enclosing ball needs at most **9**
points to determine its radius. Allow it to miss two points and
**92 points can all be essential**: removing any one strictly
decreases the optimized radius.

For fixed k ≥ 1 the largest such number in dimension d is

$$
\frac{k^k}{(k+1)^{k+1} k!}(d+1)^{k+1}+O_k(d^k).
$$

The examples can be made strongly nondegenerate by perturbation
and the usual singleton refinement. This answers the **geometric
worst-case dimension** question at the end of
[Gärtner's §8](https://jocg.org/index.php/jocg/article/download/2980/2686/7591#page=19),
not the question about sublinear random samples.

At one common radius the congruent closed balls have a k-tolerance
complex equal to a simplex boundary. This asymptotically attains
the [convex collapse bound](../tolerance-clocks/) for fixed k.
For arbitrary monotone objectives of dimension r, the exact
universal upper bound after optimization is the Erdős–Gallai
number η(r, k + 1), by the critical-family argument for tolerant
Helly. Binary objectives attain it; we do not assume these are LP-type.

**Lean scope.** [Results](../../formal/ExtremeBalls/Results.lean)
combines the explicit construction, tie removal, strict drops
for the actual infimal squared radius, common threshold, collapse
obstruction and numerical bounds. [Abstract](../../formal/ExtremeBalls/Abstract.lean)
and [Binary](../../formal/ExtremeBalls/Binary.lean) give the
universal monotone bound and equality. The LP-type interpretation,
asymptotic expansion, homology and literature comparisons are in
the manuscript.
