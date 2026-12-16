<!-- 111 entropy -->
# Attractors of lower dimension zero and a sharp pinching threshold

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/Staircase.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Two globally bi-Lipschitz, strictly contracting $C^{1,1}$
diffeomorphisms of the plane have a nontrivial attractor of lower
dimension zero. This gives a negative answer to
[Fraser's Bonus question 2, p. 4](https://jonathan-fraser.github.io/homepage/Chapter17.pdf#page=4).
The first-level pieces are disjoint. The derivatives on the attractor
are constant diagonal matrices, just as in a self-affine example.

The shear is constant across each occupied shelf, so it separates
the shelves without enlarging their horizontal widths. At depth $n$
this gives a cluster of diameter at most $2r^{4n}$, separated from
the rest of the set by at least $r^{3n}/128$, where $r=1/16$.

The paper also gives examples of each prescribed finite regularity,
and a sharp positive criterion. If the $C^{1,\alpha}$ maps have
upper Lipschitz bound $r<1$ and lower bound $b>r^{1+\alpha}$,
every non-singleton attractor has positive lower dimension, in
any dimension and without separation. Equality already permits
a planar counterexample.

## Verification

The explicit planar counterexample is proved **end to end** in Lean.
[Statement.lean](Statement.lean) states the result in Mathlib notation
using Euclidean distances and quantifying directly over proposed
covering inequalities. The spectrum consequence, higher regularity
versions and the sharp threshold are paper arguments.

From the repository root:

```sh
lake build Staircase
lake env lean -t0 -DwarningAsError=true papers/staircase/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/staircase/Audit.lean
lake env leanchecker --fresh -v Staircase
```

All 14 modules passed a clean build and kernel replay, including a
separate fresh replay. The audit covers 126 local declarations,
including 94 proof constants. Only the three standard Lean axioms
were found.
