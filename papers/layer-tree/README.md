<!-- 41 descent -->
# Triangular cost for multilinear descent through finite observations

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/LayerTree.lean) · [Modules](../../formal/LayerTree/)

Suppose a multilinear map of abelian groups vanishes when every
input has zero observation. Refine the observations, then write the
map as a sum in which each term reads one of the inputs only through
its refinement. How large must the refined labels be?

**Bound.** If the product of the finite observation groups has R
generators, each slot needs at most **1 + R(R−1)/2** times its
original number of bits. Choose the labels before seeing the map or
its target. The input and target groups can be infinite.

**Cyclic observations.** With k slots one can use R = k. For
repeated copies of *one* observation, the same label even works
in every position and for every arity up to k. The
[single scalar example in paper 39](../arity-cost/) requires an
average factor of at least k²/64 for arbitrarily large k, even with
different labels chosen after seeing the map.

**Idea.** Inspect all slots at the current depth. Choose the shortest
cyclic factor left in any observation and use its length to advance
the depth. At the next inspection the chosen slot needs no test
on the intervening interval. This costs at most one step per
generator, and at step j (starting at zero) the extra inspection
cost in each slot is at most j times that slot's original cost.

**Limits.** This is about one tuple or repeated copies, not a label
reusable against every possible partner as in [37](../local-decoder/).
At large rank [34](../twin-filtration/) can give a better guarantee.
The fixed-arity question at unbounded rank remains open here.

**Formal scope.** Lean proves the [rank and cyclic bounds](../../formal/LayerTree/All.lean),
[common label for powers](../../formal/LayerTree/Powers.lean), and
[one-length profile bound](../../formal/LayerTree/Cyclic.lean).
The finer per-step formula, elementary-divisor interpretations,
naturality in the target and comparison to the lower bound are
manuscript deductions. See [dependencies](../dependencies.md).
