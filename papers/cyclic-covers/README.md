<!-- 25 descent -->
# The exact cost of symmetry in multipartite covers

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CyclicCovers.lean) · [Modules](../../formal/CyclicCovers/) · [Finite checks](../../tools/check_cyclic_covers.py)

This answers the question in [Klyachko–Terekhov, Section 4](https://arxiv.org/abs/2602.10849v2).
The ratio of invariant to ordinary vertex cover costs can approach
3/2 on tripartite 3-uniform hypergraphs. More generally its exact
maximum over d-partite hypergraphs and part-preserving actions of
groups of order N is 2N(dL−N+1)/(dL(L+1)), where L = ⌊2(N−1)/d⌋+1.
A cyclic action attains it. We obtain the same integrality gap
against covers of denominator N, using an integer coupling from
products of two-by-two determinants.

Lean verifies the tripartite existence theorem, the finite unit-cost
transversal upper bound and matching cyclic examples, and deterministic
integer multicover rigidity assuming two expansion properties.
The high-girth construction, real and weighted extensions, general
transfer and multilinear application are manuscript arguments. Run
`python3 tools/check_cyclic_covers.py` for supplementary checks.
