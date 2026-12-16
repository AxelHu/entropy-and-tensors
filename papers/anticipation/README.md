<!-- 103 entropy -->
# A compact set with no extremal measure for the lower dimension

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/Anticipation.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

A single compact Cantor set on the real line has **lower dimension and
Assouad dimension both 1/4**, yet every nonzero finite Borel measure
supported on it has lower regularity dimension strictly below 1/4. The
measure need not be doubling or have full support. If it does have full
support, its upper regularity dimension is also strictly above 1/4.

This gives a positive answer to the existence question in
[Käenmäki and Lehrbäck, p. 2](https://arxiv.org/pdf/1609.03325#page=2)
and [Fraser, Question 17.2.1](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=2).
What fails is attainment of the **dimension**, not just of the inequality
at the endpoint exponent.

The construction delays a short string of binary digits until a sparse
set of later positions. A measure with even a modest positive lower
exponent can put little mass on the resulting long common prefix. This
forces it through relatively few other prefixes. Repeating the same
block many times turns that loss into a strict dimension gap.

For this example, the optimal common multiplicative constant for the two
ball inequalities at exponents $1/4\pm\varepsilon$ has
$\log_2 C(\varepsilon)\sim 1/(4\varepsilon)$. The same asymptotic holds
if only the lower inequality is required and arbitrary nonempty supports
are allowed.

## Verification

The **nonattainment theorem** is formalized end to end, including the
real set, compactness, both covering dimensions and the measure inequalities.
[Statement.lean](Statement.lean) states both results directly in Mathlib
notation. An empty set of upper exponents means infinite upper dimension.
The sharp asymptotic for the constant is a paper proof, not part of the
Lean theorem.

From the repository root:

```sh
lake build Anticipation
lake env lean -t0 -DwarningAsError=true papers/anticipation/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/anticipation/Audit.lean
lake env leanchecker --fresh -v Anticipation
```

All 18 modules passed a clean build and kernel replay. The additional
fresh replay also passed. The declaration audit and both independent
statements use only the standard three Lean axioms.
