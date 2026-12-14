<!-- 13 tpp -->
# Binomial rigidity for tight triple product packings

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/FlagPacking.lean) · [Modules](../../formal/FlagPacking/)

At equality in Neumann's packing bound, `n = a(b+c−1)`, the first
size satisfies **a ≥ C(b+c−2,c−1)**. Below twice this threshold
the other two sets are [subgroup cosets](../../formal/FlagPacking/Near.lean).
At the threshold all three come from [regular actions on pointed
subsets](../../formal/FlagPacking/Flags.lean); the converse is in
[Action](../../formal/FlagPacking/Action.lean) and [Converse](../../formal/FlagPacking/Converse.lean).
A separate [sharp translate bound](../../formal/FlagPacking/Orbit.lean) identifies when
the first set alone is a coset. For that case and `b ≥ c ≥ 6`, the
minimum is actually **(b+c−2)!/2**. This factorial corollary and the list
of attainable binomial equalities use the external classification of
homogeneous permutation groups and are not Lean claims.
