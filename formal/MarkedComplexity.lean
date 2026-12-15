import MarkedComplexity.Teams
import MarkedComplexity.Convolution
import MarkedComplexity.AllBlocks

/-!
# A marked complexity of two with separated tensor square

* `MarkedComplexity.counterexample`: 28 nonzero pairwise nonproportional
  binary rows with power threshold one. No estimate by any positive power
  of U₂ holds, and there are unit-valued inputs in arbitrarily large
  dimensions with U₂ arbitrarily small at the marked row and average one.
* `MarkedComplexity.control`: for the very same rows U₃ at the marked row
  controls the average with constant one and exponent one.
* `MarkedComplexity.Deduction.bold`: counterexample to Conjecture 7.2.1.
* `MarkedComplexity.Deduction.convolution`: counterexample to Conjecture 7.4.1.
* `MarkedComplexity.Deduction.all_blocks`: every block length satisfies
  circle-valued transfer but even relaxed derivability fails.
  These last three disprove entailment even for a relaxation of the rules
  (arbitrary set maps, unbounded number of CS steps). The invariant proved
  in `Deduction.sound` is preservation of exact phase relations, in every
  block length and every additive abelian group, not an analytic inequality.

The coordinates of a tensor power are indexed by lists of positions,
see `Dep`. The actual system is `mark` and `row`, with entrywise action
`project`; `read_eq` identifies the formula with the ordinary dot product.
`fourth` gives the exact fourth power of U₂. The general ring criterion,
all-prime extension and binary extremal dimension are manuscript results.
-/
