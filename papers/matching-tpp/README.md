<!-- 14 tpp -->
# Matching vectors and the triple product property

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/MatchTPP.lean) · [Modules](../../formal/MatchTPP/)

For **arbitrary subset triples**, each [product fibre](../../formal/MatchTPP/Fibre.lean)
gives an affine matching family. Conversely [two marked Heisenberg
axes](../../formal/MatchTPP/Axes.lean) realize exactly this condition. Fix the
derived group and its conjugation image. The largest ratio up to
order `n` has order **(log n)^D** when the fixed subgroup is an
abelian p-group with cyclic factors of orders `m_i` and
`D = sum(m_i − 1)`. Otherwise it grows faster than every power
of log n but is subpolynomial in n. The [finite prime-power
bounds](../../formal/MatchTPP/Consequence.lean) also determine the leading term of
the matching-family size. The mixed-characteristic asymptotics use
external results; those and the third character moment comparison
are paper arguments, not part of the formal verification.
