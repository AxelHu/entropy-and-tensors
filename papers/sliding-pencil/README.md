<!-- 32 descent -->
# Sharp height shifts and sliding pencils for trilinear maps

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/SlidingPencil.lean) · [Modules](../../formal/SlidingPencil/)

How much more information lets a subgroup test save **d powers of p at
every height**? Exactly a factor **d + 1** in log index in the worst
case. This is sharp even for one cyclic observation. The proof charges
the two directions of a grid to two complementary parts of each layer.

For trilinear phases on arbitrary finite abelian groups with bias 2⁻ᵅ,
the resulting [Eberhard](https://arxiv.org/abs/2108.01580) expansion
costs **O(α⁴ᐟ³) bits**, improving the
[7/5 exponent](../layer-packing/).
Sliding pencils control low layers via telescoping projection drops.
To remove the remaining logarithm, we instead save d powers of p in
one slot and allow d powers of excess order in another.
The sharp lower bound for the universal subgroup test
does **not** rule out linear cost for expansions.

**Formal scope.** Lean proves the [grid bound](../../formal/SlidingPencil/Grid.lean),
[cyclic examples](../../formal/SlidingPencil/Sharp.lean),
[pivot estimate](../../formal/SlidingPencil/Transaction.lean),
[sliding argument](../../formal/SlidingPencil/Slide.lean),
[two-slot exchange](../../formal/SlidingPencil/Exchange.lean) and
[log-free expansion bounds](../../formal/SlidingPencil/LogFree.lean).
The latter use natural logs, a finite cyclic target and the zero
probability into the dual. The circle identification and the
character-average interpretation are manuscript arguments. See the
[dependency notes](../dependencies.md).
