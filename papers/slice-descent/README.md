<!-- 26 descent -->
# Slice rank under field extension: sharp descent and imperfect-field counterexamples

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SliceDescent.lean) · [Modules](../../formal/SliceDescent/) · [Finite checks](../../tools/check_slice_descent.py)

Over one fixed field F₂(t₁,t₂,…) there are trilinear forms of slice rank
8^m whose slice rank over the algebraic closure is at most 3·(27/4)^m.
This disproves the unrestricted forms of
[Adiprasito–Kazhdan–Ziegler, Conjectures 1.7 and 1.16](https://arxiv.org/abs/2102.03659).
The paper gives examples in **every** positive characteristic, including
counterexamples to linear bounds for cubic strength by Birch rank for p > 3.
The perfect-field results are not contradicted.

In any fixed order d ≥ 3 a finite linear descent bound holds precisely in
characteristic zero or at finite p-rank. The sharp constant at p-rank r,
1 ≤ r ≤ d−1, is r!·(d/(r+1))^r. We give exact cover programs for all finite
purely inseparable extensions and a sharp bound for each simple extension
degree, attained over every cyclic Galois extension.

For the cubic f obtained by concatenating the three input blocks of T,
**homogeneous strength of f equals slice rank of T**, in every characteristic.
A flag of projections turns any linear zero space for f into a zero box
for T of the same codimension.

Lean proves the simple-extension bound and its cyclic sharpness, as well as
[Theorem 1.1 for all primes and all orders d ≥ 3](../../formal/SliceDescent/Failure.lean).
The [cubic result](../../formal/SliceDescent/CubicFailure.lean) includes the
exact strength identity (pointwise formulation) and counterexamples over
each rational function field Fₚ(t₁,t₂,…), with its actual algebraic closure.
The fixed-field classification, geometric dimensions, multidimensional
coupling and product identities are manuscript proofs.
