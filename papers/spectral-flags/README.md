<!-- 17 tpp -->
# Prescribing character flags in finite groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SpectralFlags.lean) · [Modules](../../formal/SpectralFlags/) · [Finite checks](../../tools/check_flags.py)

How much information is lost by retaining just the character degrees?
For fixed abelian p-group C = G′ ∩ Z(G) and bounded derived subgroup,
the largest subset TPP ratio gap for equal degree multisets at order
at most X is a power of log X up to constants. We compute the optimal
exponent from C's type partition and its conjugate. It vanishes exactly
for cyclic or elementary abelian C; we give a closed formula in exponent
p². Already for (Z/4)³, three scales give exponent 7/4, versus 1 for
any single cut.

The lower construction realizes arbitrary flags while matching group
algebras over Z[1/p] with augmentation and inversion. Lean covers the
integral second-difference construction, the embeddings, matching the
cyclic log-order spectra at all conductor cutoffs and the numerical
p² schedule bound. Representation theory, the reduction to partitions
and asymptotics are paper proofs. Run `python3 tools/check_flags.py 2 3 2 1`
for type (3,2,1) at p=2, or omit arguments for small cross-checks.
