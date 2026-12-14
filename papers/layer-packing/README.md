<!-- 31 descent -->
# Packing the torsion layers of trilinear maps

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/LayerPacking.lean) · [Modules](../../formal/LayerPacking/)

For a trilinear phase of bias ε on arbitrary finite abelian groups,
there is an [Eberhard](https://arxiv.org/abs/2108.01580) expansion
with **total denominator cost** O(log⁷ᐟ⁵(1/ε)) bits.
Each prime power is charged separately, even when repeated.
This improves the general quadratic consequence of the
[term count and common denominator](../bias-compression/).
The linear bound on the total cost remains open here.

A single pivot compresses an entire pencil at many torsion levels.
In each band of levels a separate short–short correction lets the
same lifts work throughout. On low layers, a pair of valid endpoints
can be interpolated by cutting just two slots at each bisection.
There is no homocyclicity assumption.

**Formal scope.** Lean proves the [simultaneous pencil](../../formal/LayerPacking/Pencils.lean),
[band construction](../../formal/LayerPacking/Band.lean),
[rotating bisection](../../formal/LayerPacking/Interpolation.lean),
[all-prime estimate](../../formal/LayerPacking/Estimate.lean),
[weighted expansion](../../formal/LayerPacking/Expansion.lean) and
[equality of feasible budgets](../../formal/LayerPacking/EqualCost.lean)
for integer layers and cyclic expansions. The upper estimate uses
natural logs, zero probability of the map into the dual and finite
cyclic target. The circle notation, character averaging and the
bilinear corollary are manuscript arguments. See the
[dependency notes](../dependencies.md).
