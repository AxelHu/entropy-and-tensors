<!-- 24 groups -->
# Sharp characteristic subgroup bounds and polynomial commuting probability

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/GroupCompression.lean) · [Modules](../../formal/GroupCompression/) · [Finite checks](../../tools/check_group_compression.py)

A group with a nilpotent subgroup of class at most d−1 and finite
index n has a characteristic one of index at most n^d. The exponent
is sharp. The same bound works for an outer commutator of weight d
on a normal subgroup, and the codimension analogue holds for algebra
identities. A finite group of commuting probability ε has a subgroup
B of class at most two with [G:B]·|B′| ≤ ε^(−6), or a characteristic
one with product ≤ ε^(−16).

Lean checks filtration speed, binary propagation, the finite normal-input
theorem, the finite nilpotent ambient case, both nilpotent commuting
bounds and the reduction given the Guralnick–Robinson index estimate.
The external group-theory inputs, infinite and nonnormal extensions
outside these cases, entropy, sharpness and separate slots are
manuscript proofs. Run `python3 tools/check_group_compression.py`
for supplementary checks.
