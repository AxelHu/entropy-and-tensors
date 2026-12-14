<!-- 10 tpp -->
# Sharp triple product ratios for cyclic-by-cyclic groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/DigitTPP.lean) · [Modules](../../formal/DigitTPP/) · [Finite checks](../../tools/check_cyclic.py)

Given a cyclic normal subgroup of index `r>1`, the supremum of the
subset triple product ratio is **r²**, even with a split cyclic
quotient, and is never attained. This disproves
[Hedtke–Murthy, Conjecture 7.6](https://doi.org/10.1515/gcc-2012-0006)
at index two and [Murthy, Conjecture 5.1](https://arxiv.org/abs/2512.16730v7)
at every prime index. The subgroup theorem of Murthy is unaffected.

There is a [short counterexample](../../formal/DigitTPP/Compact.lean) with group order
220 and set sizes 10, 8, 4. The general construction encodes rotating
positions in one cyclic group; [signed carries](../../formal/DigitTPP/Stride.lean)
force [alignment](../../formal/DigitTPP/Align.lean). Lean verifies the
[construction and sizes](../../formal/DigitTPP/Bound.lean), [quantitative sharpness](../../formal/DigitTPP/Sharp.lean),
[a finite penalty in the index bound](../../formal/DigitTPP/Price.lean) and an
[inversion criterion](../../formal/DigitTPP/Inversion.lean) proving the 4/3 bound
for generalized dihedral groups. The direct-product and
matrix-multiplication consequences are paper arguments.
