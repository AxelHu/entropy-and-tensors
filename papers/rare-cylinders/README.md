<!-- 119 entropy -->
# Small values on rare cylinders of analytic attractors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/RareCylinders.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Given **any** length-$n$ address prefix, how likely is an
analytic observable to be smaller than $e^{-V}$ times its
maximum absolute value on that cylinder? For real-analytic
bi-Lipschitz contractions the answer is at most

$$C \exp[-cV \min(1,V/(1+n))^\gamma] \qquad
(V\ge C(1+n)^{1-\eta}).$$

The input law is prescribed. It need not be independent or
stationary: it suffices that every next letter always has
conditional probability at least a fixed positive constant.
The exponents depend only on the ratio of the logarithmic
Lipschitz bounds. There is no separation hypothesis.

The order of the derivative used in the proof follows the
square root of the remaining log precision. This uses the
[jet budget](../analytic-thickness/) but does not require
quantitative analytic continuation. Two disjoint planar maps
show why one cannot keep a fixed exponential rate in $V$
on every sublinear window.

## Verification

[Statement.lean](Statement.lean) gives two Mathlib-only statements:

* `RareCylinderTests.schedule` proves the discrete alternative
  between a lower-order restart and fast descent.
* `RareCylinderTests.cylinder` proves the ratio bound on an
  entire subcylinder in the example, directly on the whole
  initial unit square with the displayed rational functions.

The library also checks propagation of the induction thresholds
and rates given the recursive inequalities, and an abstract
amplification estimate for a truncated clock. **The analytic
and probability theorems are paper proofs**, not end-to-end Lean
statements. In particular deriving the recursive inequalities,
choosing word lengths from the desired precision, and passing to
conditional probabilities are not formalized.

From the repository root:

```sh
lake build RareCylinders
lake env lean -t0 -DwarningAsError=true papers/rare-cylinders/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/rare-cylinders/Audit.lean
lake env leanchecker --fresh -v RareCylinders
```

All 12 modules passed a clean build, kernel replay and full fresh replay.
The audit covers 79 declarations including 64 proof constants.
Only the three standard Lean axioms were found.
