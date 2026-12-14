<!-- 16 tpp -->
# Character detection and the triple product property

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CharacterProfile.lean) · [Modules](../../formal/CharacterProfile/) · [Finite checks](../../tools/check_characters.py)

For bounded derived subgroup and p-primary C = G′ ∩ Z(G), the ordinary
character table determines the subset TPP ratio up to bounded factors.
For each c ≠ 1 in C, take the least degree of a character detecting c.
Maximize the product of one plus its log over zero-sum-free sequences in
C. This is a nonuniform refinement of the matching-vector bound, using
the [price theorem](../price-digits/). Elementary abelian C needs only a few
Plancherel quantiles.

The degree list does not suffice in general. For each prime p there
are pairs of class-two p-groups with the same types of centre, central
quotient, derived subgroup and abelianization, with isomorphic augmented
group algebras over Z[1/p] preserving inversion, but whose TPP ratios
differ by unbounded factors. This concerns specified group bases, not
different exponents for matrix multiplication.

Lean proves the two-sided finite bounds in terms of probe scales,
including density transfer without splitting, and compares these scales
to row counts of scalar bicharacters. The passage to ordinary irreducible
degrees, quantiles and examples are paper arguments; the finite script
checks spectral bands, orbit counts and small zero-free lengths.
