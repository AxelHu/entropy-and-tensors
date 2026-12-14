<!-- 34 descent -->
# Quasilinear refinement of zero boxes for multilinear maps

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/TwinFiltration.lean) · [Modules](../../formal/TwinFiltration/)

A multilinear map on arbitrary abelian groups vanishes on a product of
finite-index subgroups. Can we write it as a sum of maps that each
factor through one of the corresponding quotients? Not always. But we
can refine each b-bit quotient to **O(k² b log(2 + b)) bits** for k inputs.
The same refinements work for all targets and all maps with the given
zero box. One decoder recovers the universal tensor quotient.

For trilinear phases on finite abelian groups, the total prime-power
denominator cost of an [Eberhard](https://arxiv.org/abs/2108.01580)
expansion is **O(α log(2 + α)) bits** at bias 2⁻ᵅ, counting each term
separately. This improves the [5/4 exponent](../mixed-substitution/).
It also bounds the product of intermediate group sizes in the bilinear
formulation. Whether the logarithmic loss is necessary is left open.

**Formal scope.** Lean proves the [sweep](../../formal/TwinFiltration/Sweep.lean),
[paired filtrations](../../formal/TwinFiltration/Approximation.lean),
[exchange](../../formal/TwinFiltration/Switch.lean),
[passage to arbitrary groups](../../formal/TwinFiltration/Extension.lean),
[general theorem](../../formal/TwinFiltration/General.lean) and
[single decoder](../../formal/TwinFiltration/Quotient.lean).
The [trilinear bounds](../../formal/TwinFiltration/Quasilinear.lean)
use natural logarithms, a finite cyclic target and the zero probability
into the dual. The circle identification, character average, bilinear
formulation and comparative examples are manuscript arguments. See the
[dependency notes](../dependencies.md).
