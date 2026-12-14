<!-- 06 groups -->
# Ingleton's inequality for finite groups of nilpotency class at most three

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ClassThree.lean) · [Modules](../../formal/ClassThree/)

Every quadruple of subgroups of a finite group of nilpotency class at
most three satisfies the group Ingleton inequality. The subgroups need
not be normal. This includes class three for **both 2-groups and 3-groups**,
outside the class-less-than-prime range of the Lazard argument. In
particular it covers finite 2-Engel groups, including groups of exponent
three.

At equality every element of the remaining intersection has **two
factorizations** using the four adjacent intersections. This gives a
strict quotient bound: over a quotient with this rigidity property, the
Ingleton ratio is strictly smaller than the order of the nontrivial
kernel. Consequently the inequality also holds for **finite p-groups with
|γ₄(G)| = p**, including certain groups of class four. This does not
settle the general nilpotent or odd-order questions.

The key step is a [character descent](../../formal/ClassThree/Cut.lean) for a map into
a group of homomorphisms: a cyclic identity on its polar tensor lets
one shrink the range subgroup by a factor of `s` at domain cost at most
`s²`. It works over arbitrary finite abelian groups, avoiding division by
two or three.

## What Lean verifies

The proof is end-to-end. [`ClassThree.ingleton`](../../formal/ClassThree/Main.lean) assumes
that the third upper central subgroup is the entire finite group and
concludes the literal inequality on subgroup orders. The Lean modules
include [minimality](../../formal/ClassThree/Reduce.lean), [axis coordinates](../../formal/ClassThree/Frame.lean),
[the cyclic commutator identity](../../formal/ClassThree/Triad.lean), [the two-error count](../../formal/ClassThree/Double.lean)
and [the final bound](../../formal/ClassThree/Bound.lean). The extension includes
[`equality`](../../formal/ClassThree/Equality.lean), [`strictLossOfRigid`](../../formal/ClassThree/Strict.lean)
and [`fourth_prime`](../../formal/ClassThree/Four.lean). Mathlib's lower central series
starts at index 0, so `lowerCentralSeries G 3` denotes γ₄(G).
