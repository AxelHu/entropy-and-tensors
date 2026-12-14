<!-- 42 groups -->
# Permutation sums and the spectra of multilinear commutators

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/WordSpectrum.lean) · [Modules](../../formal/WordSpectrum/)

How often is a commutator in k distinct inputs trivial? Take **finite
groups of nilpotency class at most k**, with k ≥ 2. Use m independent
evaluations and ask if their product is trivial. For m = 1 this gives
the original probability, and for m = 2 the collision probability.

**Sharp rank.** For every bracketing and every fixed m ≥ 1, all limit
points are rational. In decreasing order the probabilities are well
ordered, of type ω^(ω^(k−1)). The last nonempty Cantor–Bendixson
derivative of their closure is {0} at stage ω^(k−1). For instance,
the class-at-most-three spectrum of Pr([[x,y],z] = 1) ends at ω².
The result holds even for finite p-groups at any one prime. No claim
is made about removing the class restriction.

More generally the word can multiply integer powers of bracketings
in arbitrary orders. Expand each bracket as UV − VU and combine the
expansions linearly with the indicated powers. The same answer holds
for every nonzero resulting symbol. A zero symbol gives the trivial
word in the stated class range.

**Two tools.** A nonzero ordered array over a finite cyclic ring
retains the full scalar bias rank when tensored with a varying form.
Next, a group of synchronized unitriangular matrices realizes the
permutation sum of an arbitrary multilinear map. Together these give
the lower bound without dropping the identities between commutators.

For a primitive symbol and a fixed finite abelian target A, observe
the word through homomorphisms from the last lower central term to A.
In the closed space of laws the points surviving stage ω^(k−2) · j
are precisely those whose translation stabilizer has order with at
least j prime factors, counted with multiplicity. The paper also
treats prescribed last terms and prescribed word subgroups.

**Exact values.** At a fixed rational probability strictly between
0 and 1 there is a finite algorithm listing all possible m and all
reduced word maps up to isomorphism. For the usual nested commutator
and m = 1 this lists the (k−1)-isoclinism classes in the class range.

**Formal scope.** Lean proves the [simultaneous tensor test](../../formal/WordSpectrum/Tower.lean),
[scalar rank](../../formal/WordSpectrum/Ceiling.lean),
[absorbing-family theorem](../../formal/WordSpectrum/Families.lean),
[moment transfer](../../formal/WordSpectrum/Complete.lean),
[matrix realization and fixed-target theorem](../../formal/WordSpectrum/Realization.lean),
[central-quotient transfer](../../formal/WordSpectrum/Measured.lean),
[common-input rigidity bound](../../formal/WordSpectrum/Rigidity.lean)
and the actual [group rank, rationality and reverse well-order](../../formal/WordSpectrum/Content.lean)
for signed products of permuted right-nested brackets with nonzero
symbol. See also the [single-commutator statement](../../formal/WordSpectrum/Spectra.lean).
These use [the bias spectrum](../bias-spectrum/), [primitive coordinates](../primitive-inverse/)
and [fixed-bias rigidity](../bias-rigidity/).

Extension to other bracketings by Jacobi, order types, p-group and
free-input refinements, prescribed subgroups, the converse via free
Lie algebras, and the classification algorithm are manuscript
arguments. Only the effective bound uses Janzer's quantitative
inverse theorem (Theorem 1.10 in the cited version).
