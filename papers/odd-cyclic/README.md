<!-- 07 groups -->
# Ingleton's inequality for odd-order abelian-by-cyclic groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/OddCyclic.lean) · [Modules](../../formal/OddCyclic/)

Let **G be finite of odd order** with an **abelian normal subgroup N**
and **cyclic quotient G/N**. Every four subgroups satisfy Ingleton.
The extension need not split, the two orders need not be coprime,
and there is no bound on the number of prime divisors of the quotient
order. This does **not** prove Ingleton for all groups of odd order.

The argument starts from an [affine-orbit estimate](https://github.com/gokhanmergen/agentic-information-theory/blob/ede49a3de40119a2ccf2dac7ee7ccd8b96d12223/attempts/ingleton-odd-order-groups/2026-12-08-claude-opus-5-5-unit-span-lemma.md)
in an unrefereed note. We give a direct injection for the required
unit-span inequality. The main step is to charge three separate losses
from projecting intersections against the exact reciprocal factor in
the kernel. In particular **images of intersections need not equal
intersections of images**.

## What Lean verifies

The proof is end-to-end: [`OddCyclic.ingleton`](../../formal/OddCyclic/Main.lean)
concludes the same literal inequality of subgroup orders as
`ClassThree.ingleton`, under the hypotheses above. The independent
lemmas include [`unitSpan`](../../formal/OddCyclic/Span.lean), [`affineCard`](../../formal/OddCyclic/Affine.lean),
[the projection bound and kernel identity](../../formal/OddCyclic/Costs.lean) and
[the defect comparison](../../formal/OddCyclic/Comparison.lean). This target reuses
only the elementary order-counting and score modules of `ClassThree`.
