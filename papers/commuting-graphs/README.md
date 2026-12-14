<!-- 40 groups -->
# Limits and rigidity of finite-group commuting graphs

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CommutingGraph.lean) · [Modules](../../formal/CommutingGraph/)

Give each vertex of a simple graph an independent uniform element of a
finite group, and require the labels at adjacent vertices to commute.
Labels can repeat. The single-edge test is ordinary commuting probability.

**Joint limits.** Take the probabilities for all tests at once, with
isolates deleted and at least one edge. Every nonzero limit has the form

> probability for a finite group H / (m^vertices · n^edges).

The positive integers m and n are intrinsic: large balanced complete
bipartite graphs read off n, and stars read off mn. They have different
effects. Keep active mass 1/m, then scale the commuting relation inside
it by 1/n. Every pair occurs. The number of prime factors of mn, counted
with multiplicity, is the exact Cantor–Bendixson rank. Zero alone remains
at stage ω. Thus all actual finite-group profiles are isolated.

**One test.** Its closed spectrum has the same finite derivative
formula, allowing *any* representation with at least the required
number of prime factors. Every point is rational. The actual spectrum
in decreasing order has type ω^ω. Unlike the single edge, the path on
four vertices misses a positive limit: **1/8**.

**Exact values and approximations.** Fixing a positive rational a/b
on even one test bounds the central quotient by exp(poly(b)) and
makes the isoclinism classes effectively listable. A lower bound alone
does not do this. At cut error ε, commuting graphons need
exp(Θ(log²(1/ε))) steps in the worst case; the upper bound uses
subgroup cosets and the lower bound permits arbitrary couplings.

**Formal scope.** Lean proves the
[joint closure](../../formal/CommutingGraph/Closure.lean),
[unique scales](../../formal/CommutingGraph/Unique.lean),
[derived sets](../../formal/CommutingGraph/Derivatives.lean),
[rank and rationality](../../formal/CommutingGraph/Classification.lean),
[reverse well-order](../../formal/CommutingGraph/WellOrder.lean),
[path counterexample](../../formal/CommutingGraph/Missing.lean),
and [fixed-value bounds](../../formal/CommutingGraph/Rigidity.lean).
The unconditional bounds use an elementary budget and the nilpotent
case of [group compression](../group-compression/). Only the faster
bounds take a Fitting estimate as explicit hypothesis. The conversion
to ordinal order type, enumeration algorithms, graphon interpretation,
compact-group corollary and sharp-order regularity estimates are
manuscript arguments.
