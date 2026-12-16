<!-- 107 entropy -->
# Prescribing the Assouad dimensions of projections and distance sets

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/AssignedGaps.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

**Which directions and pins can be exceptional?** In the plane, for
a compact Ahlfors $s$-regular set with $1\le s<2$, the answer is any pair
of at most countable sets. They can be prescribed independently, even
if both are dense.

More generally let $0<s<D$ with $D\ge 2$. List any countable family
of line projections and distances from points in $\mathbb R^D$.
Give each listed map a positive deficit $\varepsilon_j$, with

$$
\sum_j \varepsilon_j < \min(1,D-s).
$$

There is a **single compact Ahlfors $s$-regular set** whose image
under each listed map has Assouad dimension exactly $1-\varepsilon_j$,
and whose image under every other map of the two kinds has Assouad
dimension one. The bound reaches the obstruction for a single map
arbitrarily closely. We do not claim the sum condition is necessary
for several maps.

The construction is elementary. To get the planar classification,
combine it with [Wu's projection theorem, Theorem 1.7](https://arxiv.org/abs/2503.21923)
and the [countability theorem for exceptional pins, Theorem 1.2](../pruned-pins/paper.pdf).

## Verification

The Lean library proves the two-clock scheduling lemma, including
uniformity in all integer shifts. It also checks the balancing bound,
the separation of control blocks and the mixed-radix steering argument.
[Statement.lean](Statement.lean) gives independent statements of the
scheduling and steering results using only Mathlib notation.
**The geometric construction and dimension theorems are paper proofs.**

From the repository root:

```sh
lake build AssignedGaps
lake env lean -t0 -DwarningAsError=true papers/assigned-gaps/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/assigned-gaps/Audit.lean
lake env leanchecker --fresh -v AssignedGaps
```

All 18 modules passed a clean build and kernel replay, including a
separate fresh replay. The audit covers 241 local declarations,
including 174 proof constants. Only the three standard Lean axioms
were found.
