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

Lean proves the simple-extension bound, its cyclic sharpness, and the
unbounded ratio over the single characteristic-two field. The general
prime, fixed-field classification, geometric and polynomial consequences,
multidimensional coupling and product identities are manuscript proofs.
