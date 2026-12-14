<!-- 03 entropy -->
# Elementary covers and the operational power of homomorphic network coding

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/NetworkKernels.lean) · [Modules](../../formal/NetworkKernels/)

Fix an acyclic network with independent sources and ordinary source
demands. If its full source-and-link table is a subgroup up to symbol
bijections, a product of vector-linear codes over prime fields suffices.
It keeps **every source alphabet size**. The support size on every
collection of links becomes a divisor of its original size.

This addresses the network question at the end of
[Khazaei, §V](https://arxiv.org/abs/2608.09543). The homomorphic,
abelian and mixed-linear rate–capacity regions coincide, despite strict
separations of entropy cones. On the
[Chan–Grant networks](https://arxiv.org/abs/0708.4328), being an abelian
entropy profile does not by itself suffice for an abelian network
solution: the [eight-observer example](../rank-gap/) gives a counterexample even
asymptotically. The reduction **does not** preserve general privacy
constraints or apply to arbitrary nonnormal cosets.

## What Lean verifies

All names below are in the `NetworkKernels` namespace.

| Declaration | Statement |
| --- | --- |
| [`elementary_cover`](../../formal/NetworkKernels/Cover.lean) | A simultaneous divisibility theorem for the normal subgroup lattice of any finite group. |
| [`represent`](../../formal/NetworkKernels/Representation.lean) | Prime-field kernels retaining all dependencies and all independent determining families. |
| [`Representation.source`, `Representation.encoder`, `Representation.joint`](../../formal/NetworkKernels/Mixed.lean) | Bijective source coordinates of the required sizes, full-domain linear maps and all joint support divisibilities. |

Graph induction, limiting and probability arguments, prime budgets and
the application of the Chan–Grant duality are given in the paper.
