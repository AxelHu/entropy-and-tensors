<!-- 110 entropy -->
# Sharp projection spectra on regular planar sets

[Manuscript (PDF)](paper.pdf) · [TeX](paper.tex) · [Independent statement](Statement.lean) · [Lean proof](../../formal/SlopeClouds.lean) · [Audit](Audit.lean)

The projected Assouad spectrum of a compact planar set need not be almost surely constant. A single Lipschitz graph over a Cantor set answers [Falconer–Fraser–Käenmäki, Question 2.12](https://arxiv.org/pdf/2606.28830#page=10) negatively at every $0<\theta<1$.

Write $P_v$ for the coordinate along $(1,v)/\sqrt{1+v^2}$. The graph in Section 2 satisfies

$$
\dim_{\mathrm A}^\theta P_v X
\begin{cases}
\displaystyle\ge \min\{1,\tfrac12+\tfrac{\theta}{12(1-\theta)}\}, & 0<v<1,\\[3pt]
=\tfrac12, & v\ge4 .
\end{cases}
$$

For $\theta\ge6/7$ the first range has dimension one. The same two ranges give quasi-Assouad dimensions one and one-half, respectively.

## What is formally checked?

Lean proves the negative answer end to end, including compactness in the Euclidean plane, the graph inequality, the unit-vector formula for the projection, the metric covering inequalities and the quasi-Assouad limit. Nonconstancy holds for every measure giving positive mass to both $(0,1)$ and $(4,5)$, not just Lebesgue measure in this slope chart.

The independent statement uses only Mathlib objects in its definitions. It is checked directly against the exported theorem. The 19 project modules contain 238 declarations and 198 theorem constants; the separate audit permits only the three standard axioms.

## Further manuscript results

For $0<s<1$ we give sharp upper bounds for projections of Ahlfors $s$-regular sets. We also prescribe, simultaneously in all directions $V$ and parameters $\theta$, profiles of the form

$$
\min\{1,s+c(V)\theta/(1-\theta)\}.
$$

For example, every $0\le c\le s^2/(1+s)$ works if each weak superlevel set is a $G_\delta$. For upper semicontinuous $c$ up to $s$, the exact condition is $\dim_{\mathrm H}\{c\ge t\}\le s^2/t-s$ for $0<t\le s$. The directions of strict increase in quasi-Assouad dimension may be precisely any countable union of $G_\delta$ sets.

These extensions and the Ahlfors regularity verification are manuscript arguments.
