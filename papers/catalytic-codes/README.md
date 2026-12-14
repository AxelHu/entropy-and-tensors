<!-- 18 tensors -->
# Catalytic CSS reduction and the signs of graph tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CatalyticCodes.lean) · [Modules](../../formal/CatalyticCodes/) · [Finite checks](../../tools/check_catalytic.py)

For a finite abelian stabilizer state T let C be the unweighted code
on its Pauli labels. Nine copies of T are locally Clifford equivalent
to one T and four C's. This transfers the Gaussian cut formula to
quadratic-phase tensors over arbitrary fields. Some positive power of
T has a nonnegative product basis exactly when no permutation moment
vanishes. On the qubit pentagon T³ ≃ TC but no positive powers of T²
and C match, even by local invertibles.

For graphs of minimum degree two or more and girth at least five,
we recover perfect edge pairings, splittings and polarizations from
the tensors. Applications include exact copy periods on odd cycles
and a growing degree requirement for distinguishing LU orbits.
Lean checks the register and Fourier identities, scalar consequences,
the binary cancellation, and the closed-star trace and slice formulas
(including the graph-theoretic choice of private exterior neighbours).
It identifies the intrinsic axes, proves their covariance and the
grouped-product law for slice-preserving operators, and checks diagonal
normalizers and the additive recovery from edge-ratio identities.
Lean verifies both parts of Rigidity and factor closure end-to-end
for the normalized graph tensors. See `GraphTensor.tensor_rigidity`,
`GraphTensor.tensor_equivalence_gauge`, and
`GraphFactorClosure.tensor_factor_closure`. The factors are graph
states with perfect restricted pairings. For a unitary equivalence of
unit-norm factors, `UnitaryFactorClosure.tensor_unitary_factor_closure`
gives unitary factor identifications. The positivity theorem,
arithmetic classification and delayed-degree bound remain manuscript
proofs.
Run `python3 tools/check_catalytic.py` for the independent finite checks.
