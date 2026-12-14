<!-- 11 tpp -->
# Solvable covers and the two triple product ratios

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PowerCover.lean) · [Modules](../../formal/PowerCover/)

Every finite solvable group has a finite cover of the same derived
length with abelian kernel in which **all subgroups of all finite
powers** have subgroup TPP ratio one. A TPP gain from arbitrary
subsets lifts with no loss in the ratio. A marked abelian normal
subgroup can have abelian full preimage; one can even lift all
mark-preserving maps on a finite family [functorially](../../formal/PowerCover/Natural.lean).

For any fixed solvable quotient of order `r`, the subset ratio can
still approach **r²** with abelian kernel and this hereditary
obstruction. Lean verifies the [finite construction](../../formal/PowerCover/Sharp.lean),
the [cover theorem](../../formal/PowerCover/Solvable.lean), and an
[exact criterion](../../formal/PowerCover/Isoclinism.lean) for a stable cover
with central kernel disjoint from the derived group. The paper adds
the isoclinism and character consequences and a variant of the sharp
index result in nilpotency class at most three.
