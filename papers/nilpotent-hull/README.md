<!-- 122 arithmetic -->
# Extremality is not inherited from the Schubert hull

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/NilpotentHull.lean) · [Audit](Audit.lean)

A real analytic surface of 4-by-2 matrices has ordinary exponent 3/5 almost everywhere, with every point very well approximable. Its determinantal hull has ordinary exponent 1/2 almost everywhere and is even strongly extremal. Passing to graph matrices gives a counterexample to exponent preservation under the all-pencil Schubert closure. A cubic curve works as well.

* [Beresnevich–Kleinbock–Margulis, §7.2](https://www.numdam.org/item/JTNB_2015__27_1_1_0.pdf#page=29): both proposed hull equivalences fail.
* [Aka–Breuillard–Rosenzweig–de Saxcé, Remark 5.15](https://d-nb.info/1159839832/34#page=34): the proposed equality fails without the field-of-definition hypothesis. This does not contradict the positive result under algebraicity in [Schubert flags](../schubert-flags/).

The proof uses an elementary three-dimensional lattice count and a two-scale approximation construction.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the dyadic exponent calculations for the four terms in Section 4 and all coefficient pairs for both ranges in Section 5. The lattice count, multiplicity estimates, hull geometry and extremality assertions are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build NilpotentHull
lake env leanchecker --fresh NilpotentHull
lake env lean -t0 -DwarningAsError=true papers/nilpotent-hull/Audit.lean
~~~
