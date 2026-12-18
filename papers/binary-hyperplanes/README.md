<!-- 127 tensors -->
# Hyperplane products of binary division tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/BinaryHyperplanes.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Let $B:V\times V\to W$ be a symmetric bilinear map with no zero divisors.
Both spaces have dimension $N$ over the two-element field.
No associativity or unit is required.

For $N\ge4$ and **every** hyperplane $U$ in $V$, the actual products
$B(U,U)$ fill $W$. For each nonzero output, its number $m$ of ordered
representations satisfies

$$N-2\le 2m\le 2^N-N-1.$$

Dimension three fails even for field multiplication. Consequently
one cannot restrict both inputs to a common hyperplane and discard
any output direction while preserving nonsingularity in dimensions
$N\ge4$. This concerns exact-width binary multiplication tables,
not arbitrary constructions of Sidon sequences.

The proof recovers an alternating form from the singular members
of a symmetric matrix pencil. Two further consequences concern
the exact distance of its determinant to a Reed–Muller code and
reconstruction of a normalized multiplication from singularity tests.

## Verification

[Statement.lean](Statement.lean) gives the representation bounds,
surjectivity, the projection obstruction and the three-dimensional
counterexample in Mathlib notation. The library also proves the
intrinsic version under the two rank conditions in §2, and the parity
identity in §3. [ReconstructionStatement.lean](ReconstructionStatement.lean)
verifies the complete reconstruction proposition in §6: the nonsingularity
tests are the components of a single bijection, and two normalized
division tensors satisfying the hypotheses and giving identical tests
are equal. [FourCellStatement.lean](FourCellStatement.lean) also verifies
the four ordered-representation counts with prescribed input bits and
the existence of solutions for every pair of prescribed bits, in §1.
[SyndromeStatement.lean](SyndromeStatement.lean) verifies two separate
parts of §5: equality of second-order syndromes is exactly equality
modulo multilinear degree at most N−3, and the labelled simplex points
give the claimed moments. This does not yet prove the Reed–Muller
distance proposition: the determinant moments, alternating
factorization, distinctness of the witness and sharp weight bound
remain separate steps.

```sh
lake build BinaryHyperplanes
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/ReconstructionStatement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/FourCellStatement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/SyndromeStatement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/WeightStatement.lean
lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/Audit.lean
lake env leanchecker --fresh -v BinaryHyperplanes
```

The standalone audit traverses the dependencies of every local
declaration and permits only the three standard Lean axioms.

[WeightStatement.lean](WeightStatement.lean) checks the determinant's parity and the diagonal and transverse syndrome identities, and the rank-plus-two support lower bound for a positive even-rank second-moment matrix. The simplex points are distinct given independent directions. The alternating Gram factorization and its link to exact distance are not asserted by this companion.
