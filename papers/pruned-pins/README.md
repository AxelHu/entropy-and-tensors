<!-- 105 entropy -->
# Pinned distance sets of small Assouad dimension

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/PrunedPins.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

**No point need work.** A compact subset of the Euclidean plane can have
Assouad dimension at least $3/2$ while every one of its points $x$ has
a distance set $D_x(F)=\{|x-y|:y\in F\}$ of Assouad dimension strictly
below one. This gives a negative answer to
[Fraser, Question 17.9.3](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=6).
The unpinned distance set, in contrast, has full Assouad dimension by
[Fraser's Theorem 3.1](https://arxiv.org/pdf/2004.12001#page=5).

The example uses rational grids. Each rational pin gives a quadratic
test on the grid. A schedule supplies a forbidden interval for each test
at bounded gaps in scale. Each deletion costs at most one bit of
cardinality, and only a finite window of tests matters to each grid.

## How many bad pins are possible?

A bad pin is any point of the plane whose distance set has Assouad
dimension below one. The following assertions are paper proofs:

* With only one accumulation point the upper box dimension of a set of
  its own bad pins can approach two.
* If there are uncountably many bad pins, the original set has Hausdorff
  dimension strictly below one and upper box dimension strictly below
  $3/2$. Unless all but countably many bad pins are collinear, the
  upper box bound drops to one.
* The thresholds and the corresponding envelopes for the Assouad
  spectrum are sharp even when every point of the original set is bad.
  The upper bounds use [Wu's countable-exception projection theorem](https://arxiv.org/pdf/2503.21923v2#page=6).

## Verification

The **compact counterexample** is proved end to end in Lean.
[Statement.lean](Statement.lean) uses the actual Euclidean plane and
a local covering definition in Mathlib notation. The proof includes
countability, compactness, the dimension lower bound $3/2$ and the
strict upper bound for each pin in the set.

From the repository root:

```sh
lake build PrunedPins
lake env lean -t0 -DwarningAsError=true papers/pruned-pins/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pruned-pins/Audit.lean
lake env leanchecker --fresh -v PrunedPins
```

All ten modules passed a clean build and kernel replay. The fresh replay
also passed. The audit covers 119 local declarations, including 95 proof
constants. It and the independent statement use only the standard
three Lean axioms.
