<!-- 114 entropy -->
# Guarded words and low-order dimensions of self-similar measures

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/GuardedWords.lean) · [Audit](Audit.lean)

Theorem 1.1 computes the dimensions at orders 0 ≤ q < 1 on the real line by a variational principle involving exact equality of composed maps, the contraction rate and the entropy cost of a change of symbol law. It allows repeated maps, exact overlaps, negative ratios and arbitrary real parameters.

At order zero the answer is the zero of the pressure counting distinct maps, capped at one. If that pressure zero is at most one, all the low-order dimensions are the corresponding exact Rényi rates at contraction stopping times. In general the cap belongs **inside** the variational principle.

Theorem 1.2 gives an independent-code version for arbitrary rotations. Theorem 1.3 replaces that class by all ergodic processes for virtually abelian rotations, using a finite graph of frames. This includes the plane. The main device is a pair of short guarding words: a number-field or function-field product formula makes any finite list of prescribed exact quotient observations recoverable through arbitrary further concatenations, even when the next block is much longer.

The independent measure dimension theorem used in the proof has its own [complete Lean proof](../similarity-dimension/). The paper does not assert the dimension formula for each dependent process individually, or settle the full quasi-Assouad problem on the line.

## Verification

**Selected results, not an end-to-end proof.** Lean checks a uniform geometric tail majorant and the contradiction between the product formula and the per-place cancellation bounds of Section 3, allowing a fixed budget outside the finite set of places. The field construction, guard selection, valuation bounds, entropy and dimension theorems are manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build GuardedWords
lake env leanchecker --fresh GuardedWords
lake env lean -t0 -DwarningAsError=true papers/guarded-words/Audit.lean
~~~
