<!-- 02 entropy -->
# Sylow coordinates for finite groups, secret sharing and the geometry of code tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/NormalCodes.lean) · [Modules](../../formal/NormalCodes/)

A finite group need not be the direct product of its Sylow subgroups.
There is, nevertheless, a single **bijection** to their product given in
both directions by group words with constants. It takes *every* subgroup
of *every* power containing the diagonal to the product of its intersections
with the corresponding Sylow powers. The bijection need not be a group
homomorphism.

Three consequences:

- The entire diagram of normal quotients of a fixed group splits in sets.
  Every subgroup code becomes a product of its Sylow codes by independent
  permutations of the coordinate alphabets.
- The paper addresses Questions 6.1–6.6 in the author manuscript of
  [Ghasemi et al.](https://doi.org/10.1007/s10623-021-00901-8).
  In particular perfect homomorphic schemes split at any coprime
  factorization of the secret size. This fails for arbitrary coset schemes:
  the multiplication table of the symmetric group on three letters is an
  ideal indecomposable example. Ideal homomorphic schemes for a fixed access
  structure, with pointed table maps, admit a description by finite modules
  over a finitely presented ring.
- We extend the **Gaussian cut formula** in
  [Arithmetic tensor geometry, Appendix A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  from abelian subgroup codes to all finite group codes over arbitrary
  coefficient fields, and to centrally nilpotent loop codes. Factoring by
  primes and passing through successive central quotients lets us extract
  the wire using only commutative translation families. We do not assert
  this formula for arbitrary coset tensors.

## What Lean verifies

Names below are in `NormalCodes` or its `Sharing` namespace.

| Declarations | Statement |
| --- | --- |
| [`Reflexive.pattern`](../../formal/NormalCodes/Patterns.lean), [`polynomial`, `all_reflexive`](../../formal/NormalCodes/Polynomial.lean) | Matching equality patterns, polynomial coordinates and simultaneous splitting of reflexive subpowers. |
| [`natIso`](../../formal/NormalCodes/Category.lean), [`word_factor`](../../formal/NormalCodes/Code.lean) | Natural isomorphism on normal quotients and a symbol-by-symbol splitting. |
| [`coprime_split`](../../formal/NormalCodes/Sharing.lean), [`perfect_iff`, `modified_uncertainty`](../../formal/NormalCodes/Uncertainty.lean) | Coprime factorization and tests for restriction and quotient on uniform homomorphic tables. |
| [`Ideal.automatic`, `Ideal.criterion`](../../formal/NormalCodes/Ideal.lean), [`MultiplicationMix.direct`, `not_rectangle`](../../formal/NormalCodes/Latin.lean) | Additivity of pointed maps, idempotent test and multiplication-table obstruction. |
| [`CutRank.group_code`](../../formal/NormalCodes/CutRank.lean) | Flattening rank on the full ambient alphabets for every cut of a finite group code in every characteristic. |
| [`central_descent`, `Subdirect.subdirect_next`](../../formal/NormalCodes/Center.lean), [`Chart.endpoint`](../../formal/NormalCodes/Paths.lean), [`Subdirect.phase`](../../formal/NormalCodes/Phases.lean) | Central descent and local factorization of a path character for arbitrary path length. |

Lean uses the support formulation of perfectness. For these tables,
uniform coset fibres give the probability interpretation. The optional
normalization on Sylow axes, the categorical classification of ideal
sharing, uniqueness of indecomposable factors, and the spectral, loop and
cone arguments are proved in the paper,
not part of the Lean claims. In particular the spectral arguments use the cited preprints.
