<!-- 27 descent -->
# Compression and bias on finite modules

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BiasCompression.lean) · [Modules](../../formal/BiasCompression/) · [Finite checks](../../tools/check_bias.py)

For a bilinear map of finite modules over any commutative ring,
zero probability ε forces a compression of cost at most 5 log(1/ε):
the product of the two input indices and the output subgroup size
is at most ε⁻⁵. A pencil argument using subobjects instead of
complements recovers the Moshkovitz–Zhu constant over finite fields.

For a trilinear phase on arbitrary finite abelian groups, this gives
at most 5 log₂(1/ε) prime-power cyclic terms in the sense of
[Eberhard](https://arxiv.org/abs/2108.01580), with a common
denominator at most ε⁻⁵. The product of the denominators is a
different quantity. Section 5 bounds its logarithm linearly when
at most one argument at each prime has mixed cyclic orders.

Lean proves the compression and converse, and the zero box and
cyclic expansion with an explicit term count and common denominator
for finite cyclic targets. Bias there is the zero probability of
the associated bilinear map. The translation to circle phases,
abstract categorical interpretation, weighted denominator refinements
and examples are manuscript arguments. The Python checks exercise
8,609 pencils and the lifting construction for all 122 subgroups
of two small mixed-order groups.
