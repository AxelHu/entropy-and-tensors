<!-- 09 tpp -->
# Quadratic obstructions to subgroup triples in two-step groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/QuadraticTPP.lean) · [Modules](../../formal/QuadraticTPP/)

Let `X,Y,Z` be subgroups of a finite group `G` of class at most two.
If `xyz=1` has just the trivial solution, put `T=|X||Y||Z|`.
Then **T⁵ divides |G|⁶**, and the square of `T/|G|` is at most the
largest complex irreducible degree. In particular no single subgroup
triple here can beat the third character moment in the Cohn–Umans
test for matrix multiplication. This does not cover arbitrary subsets
or simultaneous triples.

The fifth-power bound is attained over every finite field, with
group order `q⁵` and subgroup orders `q²`. Equality triples can be
classified by quadratic maps. The ratio bound also removes the
exception in [Murthy, §6](https://arxiv.org/abs/2602.15796v3)
for groups with character degrees 1 and p.

Lean proves the [three divisibilities and central-character refinement](../../formal/QuadraticTPP/Bound.lean),
the [bound by the central-character formula for the third moment](../../formal/QuadraticTPP/Moment.lean)
and the [matching construction](../../formal/QuadraticTPP/Sharp.lean).
The core is a [ramification and character selection lemma](../../formal/QuadraticTPP/Select.lean)
and a [two-copy bound](../../formal/QuadraticTPP/Width.lean). Translation of the formula
to irreducible degrees, strictness, the fusion-category observation, the
order-p refinement, categorical classification, and extension to multiple
solutions are paper arguments.
