<!-- 81 tensors -->
# Graph menus for asymptotic circuit complexity

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/GraphMenus.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

How much can arbitrary tensors cost compared with graph tensors in
the same local dimensions? For the **worst asymptotic circuit
exponents**, over every field and in every order $k\ge2$, we obtain

$$
1\le\frac{\gamma_k}{\gamma_k^{\rm GT}}\le\sqrt{2-2/k}.
$$

This improves $2-2/k$ in [Zhou, Theorem 6.12](https://arxiv.org/abs/2611.38525v3).
It does not settle whether the ratio tends to one in
[Problem 8.4](https://arxiv.org/pdf/2611.38525v3#page=149).
The new factor is sharp **for the intermediate price comparison**:
a regular simplex obstructs every smaller factor.

* It takes $\exp(\Theta(k))$ graphs to dominate all those prices,
  even allowing fractional edge weights. For the upper bound at the exact
  factor, half-integral weights suffice, and in even orders one can
  use just perfect matchings.
* In even orders the worst graph exponent equals the limiting cost
  exponent of the direct sum of **all perfect matchings** as the
  common edge dimension tends to infinity. In odd orders the
  corresponding near-perfect matchings lose at most a $1/k$ fraction.
  Each summand alone has exponent one. The proof handles all mixtures;
  it does not assume that asymptotic circuit size is subadditive.
* Even the sum or the paired product of **two** suitably chosen
  Hamiltonian paths can have exponent $\Omega(\sqrt k)$ and
  $\Omega(\gamma_k/\log k)$, although each path has exponent two.

## Verification boundary

The [standalone statements](Statement.lean) expose five interfaces.
The first three are the weighted radius estimate on a space with the
quadratic convexity inequality, the Euclidean simplex obstruction,
and the clipped-radius estimate for a matrix-entry cap. The last two
are uniformity from estimates on every ray and the normalized circuit
comparison **given** the listed comparison, expansion and price inputs.

For the last interface take $P=\log_n\phi(T)$, $g=\tfrac12\log_n\phi(G_j)$
and $X=\log_n\widetilde{\mathrm C}(T)$. The cost arrays are
$\tfrac12\log_n(1+\mathrm C)$ on mixed products and powers of the menu
sum; use $R=\gamma_k^{\rm GT}$ and $L=\tfrac12\log_n J$ for $J$ graphs.
The graph menu for this implication contains all half-integral extreme
points. The thinner menu is not required for the circuit bound.

Lean does not formalize the cited tensor theory, the verification of
these inputs on tensors, the perfect matching and small-menu refinements,
the circuit contraction argument or the two-path example.
The article distinguishes these steps from the checked inequalities.

```sh
lake build GraphMenus
lake env lean -t0 -DwarningAsError=true papers/graph-menus/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/graph-menus/Audit.lean
lake env leanchecker --fresh -v GraphMenus
```
