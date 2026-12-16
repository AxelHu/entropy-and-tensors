<!-- 117 entropy -->
# Quantitative continuation and thickness of analytic attractors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/AnalyticThickness.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

A nontrivial attractor of real-analytic bi-Lipschitz contractions
can have [lower dimension zero](../sparse-markers/). How large can
its empty annuli be? For all sufficiently small outer radii $R$,
their log width is $O(|\log R|^{1-\eta})$ for some $\eta>0$.
Below that threshold every ball centered on the set supports a
probability with a power-law mass bound. This also holds for every
nonconstant real-analytic image, with the same exponents for a
given system. No separation or algebraicity is required.

A family of four-map examples in the plane gives gaps of order
$|\log R|^{\log m/\log(2m)}$ for every odd $m\ge3$.
Thus no positive $\eta$ works for all systems.

The main tool is quantitative analytic continuation from the
attractor in its minimal analytic coordinates. Newton interpolation
of fractional iterates works even for repeated or very close
eigenvalue products.

## Verification

[Statement.lean](Statement.lean) isolates two estimates, with
Mathlib-only statements.

* `ScaleEstimates.stieltjes` checks the polynomial remainder identity
  and weighted coefficient bound for arbitrary probability mixtures
  of the normalized resolvents, with no separation between nodes.
* `ScaleEstimates.visibility` checks cost decay and the existence of
  a visible scale for histories satisfying the jet inequalities.

**The analytic continuation, geometric theorems and examples are
paper proofs**, not end-to-end Lean theorems. In particular the
choice of the Stieltjes law, the analytic normal form, the deduction
of the jet inequalities and the passage to covering measures are
not formalized.

From the repository root:

```sh
lake build AnalyticThickness
lake env lean -t0 -DwarningAsError=true papers/analytic-thickness/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/analytic-thickness/Audit.lean
lake env leanchecker --fresh -v AnalyticThickness
```

All 12 modules passed a clean build and kernel replay, including
a separate fresh replay. The audit covers 199 local declarations,
including 136 proof constants. Only the three standard Lean axioms
were found.
