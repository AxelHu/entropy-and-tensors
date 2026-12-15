import ClockProjections.Selection

/-!
Quantitative prediction transport for diagonal clocks.

* `ClockProjections.interval_transport` bounds the number of
  starting times at which no pairwise split works.
* `ClockProjections.select` selects a common split on a positive
  fraction, with a finite sum-of-products price for exceptional times.
* `ClockProjections.finite_transport` works with general sample sets
  and a subset return bound in place of intervals.

These theorems concern the finite arithmetic step, not the entropy
or dimension limits in the companion paper.
-/
