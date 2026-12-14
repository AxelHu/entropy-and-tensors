<!-- 12 tpp -->
# Near-tilings and the triple product property

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/NeumannGap.lean) · [Modules](../../formal/NeumannGap/)

For TPP subset sizes `a,b,c` in a group of order `n`, failure of
`a(b+c) ≤ n` with `b ≥ c ≥ 2` forces both
**n ≥ 1 + b²(c−1)** and **n > (1 + √(b/c))ᶜ**.
These answer the [questions on p. 236 of Neumann (2011)](https://doi.org/10.1112/S1461157010000288):
[all three strengthened inequalities](../../formal/NeumannGap/Log.lean) hold for
proper triples if `abc ≥ n ln n`, and
[8β(G)² ≤ n³](../../formal/NeumannGap/Capacity.lean) holds at every order **n ≥ 21**.
This cutoff is exact: the [affine group of order 20](../../formal/NeumannGap/Example.lean)
realizes (4,4,2). The finite bounds use [weighted transfers](../../formal/NeumannGap/Flow.lean)
and a [second-neighborhood count](../../formal/NeumannGap/Cubic.lean), not the
[asymptotic removal bound](https://arxiv.org/abs/2309.03878) or a small-group database.
