<!-- 120 arithmetic -->
# Schubert data suffice in the subspace theorem for manifolds

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SchubertFlags.lean) · [Audit](Audit.lean)

An affirmative answer to the question of Breuillard and de Saxcé at the end of [§1.8, JEMS p. 4291](https://ems.press/content/serial-article-files/48218?nt=1#page=19). Their product theorem and strong parametric theorem for analytic manifolds hold when the **Schubert closure** is defined over the algebraic numbers. In particular the Plücker closure need not be algebraic over the rationals.

Theorem 4.1 is the deterministic step. For a sequence of moving integral sublattices, a rational flag records how they intersect fixed rational subspaces. A second flag on each quotient identifies the algebraic change of scale to which the single-matrix subspace theorem applies. Only the second flags have to be algebraic. Proposition 5.1 isolates the metric step in a finite-scale form.

The proof uses the algebraic singleton case of the classical parametric subspace theorem.

## Verification

**Selected results, not an end-to-end proof.** Lean proves the flag step in Section 5 for an arbitrary lattice with a submodular real function, reducing a bound for comparable elements to one for all elements with loss at most the length of the chain plus one. Analytic estimates, Schubert and Diophantine assertions are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SchubertFlags
lake env leanchecker --fresh SchubertFlags
lake env lean -t0 -DwarningAsError=true papers/schubert-flags/Audit.lean
~~~
