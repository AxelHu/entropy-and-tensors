<!-- 33 descent -->
# Mixed substitution for trilinear maps on finite abelian groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/MixedSubstitution.lean) · [Modules](../../formal/MixedSubstitution/)

For a trilinear phase of bias 2⁻ᵅ, an
[Eberhard](https://arxiv.org/abs/2108.01580) expansion can have total
denominator cost **O(α⁵ᐟ⁴) bits**, counting each cyclic term separately.
This improves the [4/3 exponent](../sliding-pencil/). It also bounds the
product of three intermediate group sizes for a bilinear map with a
given zero probability. A linear bit bound remains open here.

Two inputs only need approximations after scaling. An error divisible by a
high power of p is absorbed by the remaining input, which
admits a bounded-order representative with an exact short lift.
Two nested grids charge the fine cuts to the lengths of local intervals
of a filtration.

**Formal scope.** Lean proves the [relative cut](../../formal/MixedSubstitution/PrefixCut.lean),
[two grids](../../formal/MixedSubstitution/Slot.lean),
[mixed substitution](../../formal/MixedSubstitution/Transfer.lean),
[band](../../formal/MixedSubstitution/Octaves.lean) and
[global bounds](../../formal/MixedSubstitution/FiveFourths.lean).
The latter use natural logs, a finite cyclic target and zero probability
into the dual. The circle identification, character average, separate-prime
refinement and bilinear application are manuscript arguments. See the
[dependency notes](../dependencies.md).
