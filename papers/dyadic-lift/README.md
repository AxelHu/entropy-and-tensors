<!-- 23 tensors -->
# Dyadic lifting and ordered isometry

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/DyadicLift.lean) · [Modules](../../formal/DyadicLift/) · [Finite checks](../../tools/check_dyadic.py)

Simultaneous congruence of **ordered** matrices over Z/2^s, even singular
ones, admits deterministic polynomial-time decision, construction,
counting and automorphism generators. This includes the ordered
alternating subproblem in [Sun, Theorem 2.1](https://arxiv.org/abs/2611.05920).
The same method works for affine transport of arbitrary ordered quadratic
functions on finite abelian 2-groups, with mixed cyclic orders. It also
handles central extensions with the map on the central kernel
**prescribed**, not unrestricted class-two group isomorphism.

We extend the symmetrized-error method of the characteristic-two
[preprint contributed by Ganz](https://hexagonmath.org/2612.01549v1).
Even when intermediate layers have large exponent, the full attainable
errors after the first lift form additive cosets with a binary obstruction.
Over the 2-adic integers, Smith data give a sharp precision guarantee
and the eventual density of raw congruences, including nonlifting ones.

Lean checks the depth, corner split, exact error-orbit theorem,
double-cover identities and integral chart identities. The algorithm,
complexity, counting and applications are manuscript proofs. Run
`python3 tools/check_dyadic.py` for supplementary checks.
