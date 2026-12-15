<!-- 46 groups -->
# Fixed-point ratios in nilpotent groups and polynomial congruences

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/NilpotentSystems.lean) · [Modules](../../formal/NilpotentSystems/)

Let a finite group of class at most n+c act transitively, and take an
element in its nth lower central subgroup. Which proportions of the
points can it fix?

**Exact transfer.** These ratios are precisely the solution densities
of systems of polynomial congruences of degree at most c. Neither the
modulus nor the number of variables or equations is bounded. Every
ratio occurs for a single nested commutator of length n in a faithful
transitive action of a metabelian group. For c ≥ 1 they are also
exactly the probabilities that a word in homomorphisms and constants
with target of class at most c belongs to a given subgroup. Even
agreement of two embeddings on right cosets, with a constant shift,
suffices. The subgroup need not be normal.

The equivalences work jointly and at each prime. By
[exact finite models](../polynomial-spectrum/), the sets of
probabilities are closed, rational and decidable, and for c ≥ 1
the last nonempty derivative is {0} at stage ω^(c−1).

**Small supports.** The minimum positive proportion moved is 2^(−c).
For c ≥ 2 the full list below twice that minimum is
2^(1−c)(1−2^(−j)) for j ≥ 1, plus 1/3 and 4/9 when c = 2,
2/9 when c = 3 and 1/9 when c = 4. In faithful actions the normal
closure in this range is elementary abelian; we determine all its
possible orders. There is also a sharp minimum and a rigidity
theorem for each prime separately.

**Formal scope.** Lean proves the [weighted subgroup descent](../../formal/NilpotentSystems/Incidence.lean),
[uniform sampling](../../formal/NilpotentSystems/Sampling.lean),
[incidence and agreement equalities](../../formal/NilpotentSystems/Agreements.lean)
and [fixed-point equalities and last derivative](../../formal/NilpotentSystems/Integration.lean)
for one test, without prime restrictions, using additive differences
on finite abelian groups. It proves the [motion bound](../../formal/NilpotentSystems/Distance.lean),
[dyadic examples](../../formal/NilpotentSystems/Dyadic.lean),
[four-translate reduction](../../formal/NilpotentSystems/Six.lean)
and [commuting conjugates and exponent-six bounds](../../formal/NilpotentSystems/SmallHull.lean).

The general filtered-map and ordinary congruence versions, joint
and prime-specific refinements, effective and Boolean conclusions,
the full small-support classification and prime rigidity are
manuscript arguments.
