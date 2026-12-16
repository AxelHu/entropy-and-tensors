<!-- 104 entropy -->
# Self-similar sets with small box dimension and full quasi-Assouad dimension

[Manuscript (PDF)](paper.pdf) · [TeX](paper.tex) · [Independent statement](Statement.lean) · [Lean proof](../../formal/RotationClouds.lean) · [Audit](Audit.lean)

Three rational similarities in Euclidean three-space answer [Fraser's Question 17.5.3](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=3) negatively. They have a common contraction ratio and no exact overlaps. The [planar example](../triangle-clouds/) treats dimension two by a different mechanism. Neither construction settles the one-dimensional question.

Take the two rotations through cosine 3/5 and sine 4/5 in the first two and last two coordinate planes, and scale both about 0 by $t$. Add the homothety about $(0,1,0)$ of the same ratio $t$. For $0<t\le 1/25$ the attractor $K$ has

$$
\dim_{\rm B} K \le \frac{\log 3}{-\log t}
 <\frac{\log 2}{\log 5}\le\dim_{\rm qA} K.
$$

Global covers cost at most $3^n$ at scale $t^n$. But **one** ball of radius $t^n$ contains the images of the second fixed point under all $2^n$ rotation words. Reduction modulo five reads their first letter, so they are all distinct and their separation is at least $(t/5)^n$.

## What is formally checked?

Theorem 1.1 (the strict counterexample) is proved end to end. The independent statement uses the Euclidean metric, not a word metric or a discrete surrogate. It specifies all maps, the compact nonempty invariant-set equation, the covering exponents and the limits explicitly. The proof verifies:

* bijectivity, the similarity identities and injectivity of the function on **all finite words**;
* existence and uniqueness of the compact attractor;
* finiteness of the covering numbers and existence of the box limit at all real radii;
* the upper local exponent with $0<r\le R^{1+\delta}$, its limit as $\delta\downarrow0$, and the strict gap;
* arbitrarily small upper bounds along $t=25^{-m}$.

There is no spectral-gap input to the Lean theorem. The integer calculation in [Numerators](../../formal/RotationClouds/Numerators.lean) uses kernel reduction to check a small predicate over the 125 triples modulo five.

## Further paper results

Sections 2–4 show that the same examples in fact have full quasi-Assouad dimension, and give free rational three-map examples in every dimension at least three. Their Assouad spectrum is strictly above the box dimension at every positive parameter and equals the ambient dimension near 1. A further family makes the ratio between the spectrum and the box dimension approach the universal upper bound $1/(1-\theta)$ at any fixed $0<\theta<1$.

These strengthenings are manuscript proofs, not part of the Lean statement. They use [Benoist and de Saxcé, Theorem 1.2](https://arxiv.org/pdf/1405.1808#page=2) for spectral gap and [Hochman, Corollary 1.6](https://arxiv.org/pdf/1503.09043#page=8) for equality at the similarity dimension for every common ratio $0<t<1/3$. The elementary counterexample itself uses neither.
