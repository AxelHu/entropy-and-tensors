<!-- 106 entropy -->
# A triangle with full quasi-Assouad dimension and terminal amplification

[Manuscript (PDF)](paper.pdf) · [TeX](paper.tex) · [Independent statement](Statement.lean) · [Lean proof](../../formal/TriangleClouds.lean) · [Audit](Audit.lean)

Let $\beta$ be the real root of $x^3-2x-2$ in $(7/4,9/5)$.
Shrink towards each vertex of a right isosceles triangle by $t=1/\beta$.
No two words give the same map, and the attractor satisfies

$$
 \dim_{\rm B}K\le \log(3)/\log(\beta)<2=\dim_{\rm qA}K.
$$

This answers [Fraser's Question 17.5.3](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=3) in the plane. It does **not** give a counterexample on the line.

A vertical side is wholly present. Its $2^n$ images by the two horizontal maps have abscissae separated by at least $c2^{-n}$, by the odd cubic norm. Some horizontal interval of length $t^n$ therefore captures at least a constant times $(2t)^n$ of them. At resolution $c'2^{-n}$ each supplies that many points again in the vertical direction.

## What is formally checked?

The complete dimension gap above is proved in Lean, including the two dimension limits over positive real parameters, a fixed positive gap at which the local exponent already equals two, and all finite words (not only words of a prescribed length). The external statement specifies the Euclidean space, maps, cubic, compact invariant-set equation, metric covers and limits.

The arithmetic proof uses a positive quadratic form for the two conjugates. It checks the cubic norm and parity identity directly, without any theorem on algebraic Bernoulli convolutions. There are 22 project modules including the root, with 226 declarations and 174 theorem constants. The auxiliary audit permits only the three standard axioms.

## Further manuscript results

* The Assouad spectrum is two for $\theta\ge\log_2\beta$ and strictly exceeds the box dimension at every $0<\theta<1$.
* A finite entropy argument lets translations from older words fill a line at the scale of a later word. This gives another three-map example at the rational ratio $4/7$.
* In each dimension $d\ge2$, only $d+1$ positive homotheties with rational coefficients suffice for full quasi-Assouad dimension and box dimension tending to one.

These three assertions are outside the Lean formalization.
