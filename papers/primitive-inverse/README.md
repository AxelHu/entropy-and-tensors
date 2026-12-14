<!-- 36 descent -->
# Primitive coordinates and the partition-rank inverse theorem

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PrimitiveInverse.lean) · [Modules](../../formal/PrimitiveInverse/)

A short proof of a known qualitative theorem: for fixed arity and
finite field, a positive lower bound on bias bounds partition rank
independently of the input dimensions. This is not a new quantitative
bound. See [Janzer](https://arxiv.org/abs/1902.11207),
[Milićević](https://arxiv.org/abs/1902.09830) and
[Chen–Ye](https://arxiv.org/abs/2611.30721).

On each support take a basis of sequences of forms modulo products
on smaller supports. Any finite list of distinct basis elements becomes
jointly uniform. If a family of equations has a dense common zero set,
all the equations lie in the ideal of finitely many basis elements.
Applying this to the rows of a tensor closes the induction.

For vector-valued maps we also obtain a common factorization that
preserves the kernels of a whole family except on a small set. The
estimated kernel is always contained in the true one. The error can
be prescribed as a function of the size of the factorization.

**Formal scope.** Lean proves the [prime-field inverse theorem](../../formal/PrimitiveInverse/Inverse.lean)
through [primitive coordinates](../../formal/PrimitiveInverse/Frame.lean),
[joint uniformity](../../formal/PrimitiveInverse/Equidistribution.lean),
[escape from the ideal](../../formal/PrimitiveInverse/Escape.lean),
[the density argument](../../formal/PrimitiveInverse/Thin.lean)
and [row compression](../../formal/PrimitiveInverse/Slicing.lean).
The [root theorems](../../formal/PrimitiveInverse.lean) discharge
`FieldInverse` in the [bias spectrum paper](../bias-spectrum/).
In particular `PrimitiveInverse.eberhard` proves the three answers to
[Eberhard's Problem 4.3](https://arxiv.org/pdf/2108.01580#page=12)
without an external rank hypothesis. The extension to arbitrary fixed
finite fields and the simultaneous kernel theorem are manuscript
arguments. See the [dependency notes](../dependencies.md).
