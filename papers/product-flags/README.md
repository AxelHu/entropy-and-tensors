<!-- 123 tensors -->
# A sharp logarithmic law for growing products

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ProductFlags.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Grow two sets one element at a time in any group. Equivalently for this
result, grow two subspaces one dimension at a time in a division ring
over a central field. Let $d(n)$ count the elements of the product, or
the dimension of its linear span.

* A single product may cost only $n$, but $d(n)$ is at least $2n-2$
  infinitely often.
* At most a $\log_2 r$ fraction of the sizes, in upper logarithmic
  density, can satisfy $d(n)\le rn$ for $1\le r\le2$.
  The least possible logarithmic mean of $d(n)/n$ is $1/\ln 2$.
* A single tower of index-two extensions attains the bounds at all
  thresholds. The paper gives an exact finite version with partial periods,
  and characterizes equality at dyadic cutoffs.

The proof combines a Kemperman transform with an optimization over the
intervals on which the product stays constant. The quadratic-graph
application limits a specific approach to [Erdős problem 39](https://www.erdosproblems.com/39);
it does **not** give an upper bound on arbitrary Sidon sequences.

## Verification

[Statement.lean](Statement.lean) uses only Mathlib notation in the statements.
`ProductFlagTests.sets` and `.spaces` give the arbitrarily late bound and
the two sharp finite inequalities (the integrals written as exact sums).
`.set_flag` and `.space_flag` give attaining infinite flags, the latter
in the algebraic closure of every prime field. The library also checks the
closed forms for their costs. [AsymptoticStatement.lean](AsymptoticStatement.lean)
checks the limiting upper harmonic frequency and lower discrete mean,
including both limits for the dyadic attaining profile. The sums start
at size two (a size-one term divided by log N vanishes). The integral interpretation, extra factors and the storage-exponent
application remain manuscript arguments. The formal-scope paragraph in
the PDF predates the supplementary proofs below.

```sh
lake build ProductFlags
lake env lean -t0 -DwarningAsError=true papers/product-flags/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/product-flags/AsymptoticStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-flags/RigidityStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-flags/StabilityStatement.lean
lake env lean -t0 -DwarningAsError=true papers/product-flags/Audit.lean
lake env leanchecker --fresh -v ProductFlags
```

The standalone audit traverses all local declarations and accepts only
the three standard Lean axioms.

[RigidityStatement.lean](RigidityStatement.lean) proves that equality with the logarithmic lower envelope forces a dyadic cutoff and the unique block profile, together with the normalized subgroup step.
[StabilityStatement.lean](StabilityStatement.lean) proves the full
classification under fixed translations, for both groups and division rings,
as well as the near-optimal stability statement with true maximal plateaus.
For fields of characteristic different from two,
[FieldGraph.lean](../../formal/ProductFlags/FieldGraph.lean) verifies that the
square graph is Sidon and that squares span the product space.
