<!-- 116 entropy -->
# Exact overlap rates with a dependent clock

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/DependentClock.lean) · [Audit](Audit.lean)

For scalar similarities in any finite dimension, with arbitrary real coefficients, the exact composition entropy formula holds for every stationary ergodic input whose **absolute contraction ratios alone** have a nonsingular cut: across some finite gap the joint law of past and future is not mutually singular to their product. This includes finite mutual information across one cut. The translations may carry long-range dependencies.

Theorem 1.2 also allows a change of clock with a tight discrete error, including an independent balanced irrational rotation coding superimposed on a random clock. The main estimate controls delayed mass assigned by overlapping clock words. It replaces the arithmetic displacement step in the [stationary projection argument](../real-overlap/).

For a self-similar set on the line, the exponential rate of clustering **distinct maps** is the maximum entropy rate hidden by an exact point on the canonical subshift. A counterexample to equality of quasi-Assouad and Hausdorff dimensions would require a maximizing process with a singular clock at every gap, not even approximable by the changes of clock above. The general line problem remains open here.

## Verification

**Selected results, not an end-to-end proof.** Lean checks the deterministic tail split, survival after a gap and a moment cut-off inequality used in Section 2. The coupling, probabilistic and ergodic arguments, sparse-scale estimates and final results are manuscript proofs.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build DependentClock
lake env leanchecker --fresh DependentClock
lake env lean -t0 -DwarningAsError=true papers/dependent-clock/Audit.lean
~~~
