<!-- 45 descent -->
# Integer covers in scalar tensors over prime-power rings

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PricedCover.lean) · [Modules](../../formal/PricedCover/)

**The gap.** A scalar multilinear map on free modules over Z/pᵐ
vanishes on a product of subgroups of total log-index β. What does
it cost to write the map as a sum where each term factors through
a label in one input slot? If σ is the minimum total log-index
of these labels and k ≥ 3 is the number of slots, the sharp ratio is

    sup σ/β = m(2kn+1−m) / (kn(n+1)),    n = ceil(m/k).

This is 1 over the prime field, 2−1/k modulo p², and tends to k
at fixed arity. We prove attainment for k ≥ 4; the statement for
k = 3 is a supremum. Mixed-order inputs are different; compare
[39](../arity-cost/). These are not arbitrary bipartition costs.

**The method.** Encode integer covering problems by independent
coefficient labels in one extra slot. Even arbitrary changes of
basis cannot improve on the resulting budget region. Random
replication removes this slot, with loss O(Q^(3−k)) in weighted
cost for Q replicas. The leading coefficient of the typical bias
counts optimal additive covers. A schedule of m−1 tickets and a
truncated staircase give matching upper and lower bounds. The
paper also treats teams of slots, unequal costs and the sharpness
of the amortized bilinear sum bound in [43](../block-descent/).

**Lean.** The finite results include [tagged budgets](../../formal/PricedCover/Exact.lean)
and their [endpoints](../../formal/PricedCover/Endpoints.lean),
[replication](../../formal/PricedCover/Scalar.lean),
[weighted loss](../../formal/PricedCover/Budget.lean),
[exact first moment](../../formal/PricedCover/Mean.lean) and
[variance](../../formal/PricedCover/Variance.lean),
[quota rounding](../../formal/PricedCover/Balanced.lean),
[capped obstruction](../../formal/PricedCover/SharpCap.lean),
[free-input bound](../../formal/PricedCover/Frame.lean),
[approaching the bound](../../formal/PricedCover/FiniteGap.lean),
[attainment](../../formal/PricedCover/Attainment.lean),
[team rounding](../../formal/PricedCover/Conversion.lean) under
the stated extension property, and the [deadline bound](../../formal/PricedCover/Deadline.lean).
In the quota statements the Lean variable n is one less than n
above. Finite counts give existence estimates with their own
constants. Limits, real-variable arguments, tail estimates beyond
these counts, the bilinear application, profile and clone formulas
are manuscript deductions.
