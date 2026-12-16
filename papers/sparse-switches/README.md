<!-- 126 arithmetic -->
# Badly approximable points beyond dynamical dimension

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SparseSwitches.lean) · [Audit](Audit.lean)

This paper addresses [Questions 5.1 and 5.3 of Das, Fishman, Simmons and Urbański](https://arxiv.org/pdf/1608.03225#page=18).

* Every hyperplane absolute winning set meets an irreducible Barański sponge with distinguishable coordinates in full Hausdorff dimension. No equality of Hausdorff and dynamical dimensions is assumed. Sparse independent choices added to an arbitrary Frostman distribution make this possible.
* Two strongly separated smooth contractions in the plane have an attractor with exactly one badly approximable point. Each proper real analytic zero set meets this attractor in only finitely many points.

The positive argument extends to nonlinear coordinate systems under a coordinate comparison hypothesis. The nonlinear existence question (5.2) was previously answered by [Anttila, Fraser and Koivusalo](https://arxiv.org/abs/2603.11822).

## Verification

**Selected results, not an end-to-end proof.** Lean checks the mass bound for a thin strip under a mass-preserving flip of a finite weighted cell, and the thickness budget when deleting children in the game. The construction of switches, the dimension and winning results, and the smooth counterexample are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SparseSwitches
lake env leanchecker --fresh SparseSwitches
lake env lean -t0 -DwarningAsError=true papers/sparse-switches/Audit.lean
~~~
