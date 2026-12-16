<!-- 121 tensors -->
# The sharp prefix cost of colouring a growing clique

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PrefixColours.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Properly colour every edge of an infinite complete graph. Let $m(n)$ be
the number of colours seen on the first $n$ vertices. The least possible
$\limsup m(n)/n$ is **$\sqrt{2}$**.

* A single commutative multiplication table with $i\star(i\star j)=j$
  uses only the first $\lfloor\sqrt{2}n\rfloor$ symbols on each
  $n\times n$ prefix, even including its diagonal.
* The lower bound only requires a proper array off its diagonal, not
  symmetry. For any $r<\sqrt{2}$, keeping the prefix cost below $rn$
  over a sufficiently long range of scales requires deleting a positive
  proportion of the entries. The proof prices each occurrence by its
  row and column, using the first appearance of its symbol.

For an application, consider bilinear maps over a field without zero
divisors. If the span of the products of the first $n$ input directions
has dimension at most $rn$ eventually, $r<\sqrt{2}$, a positive
fraction of all basis products must mix several output coordinates.
This is an obstruction to a sparse-table approach to
[Erdős problem 39](https://www.erdosproblems.com/39), **not** a bound on
arbitrary Sidon sets.

## Verification

[Statement.lean](Statement.lean) states the following in Mathlib notation:

* `PrefixColourTests.lower`: the lower bound for arbitrarily late prefixes;
* `PrefixColourTests.upper`: a single symmetric involutive table with the exact integer cap;
* `PrefixColourTests.density`: the finite lower bound on the number of holes.

The library also proves the weighted prefix and annulus inequalities.
The additional stability statement, expectation argument and
bilinear application are proved in the paper, not in Lean.

```sh
lake build PrefixColours
lake env lean -t0 -DwarningAsError=true papers/prefix-colours/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/prefix-colours/Audit.lean
lake env leanchecker --fresh -v PrefixColours
```

All 13 modules passed a clean build and individual kernel replay.
The audit covers 229 declarations, including 198 proof constants,
with only the three standard Lean axioms.
