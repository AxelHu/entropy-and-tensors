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
covering inequalities. The full negative Theorem 1.1 now also includes
the same example's zero lower spectrum at every $3/4\leq\theta<1$,
including the endpoint. [Spectrum](../../formal/Staircase/Spectrum.lean)
fixes a finite net in a rescaled Euclidean ball and uses the prescribed
resolution $R^{1/\theta}$, rather than choosing the two radii independently.
[CriticalEstimateStatement.lean](CriticalEstimateStatement.lean) checks
the critical example's two exact Euclidean matrix bounds and uniform
resonant iteration/adjacent-shelf gap, from the stated derivative margins
and a common geometric majorant on the iteration defects. It does not
construct or verify the actual critical maps, the derivative and orbit
estimates for them, or the resulting attractor statement. The full
higher-regularity variants and the two pinching theorems remain manuscript
arguments. The PDF's formal-scope paragraph predates these additions.

From the repository root:

```sh
lake build Staircase
lake env lean -t0 -DwarningAsError=true papers/staircase/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/staircase/CriticalEstimateStatement.lean
lake env lean -t0 -DwarningAsError=true papers/staircase/Audit.lean
lake env leanchecker --fresh -v Staircase
```

The expanded proof and independent statement compile. The standalone audit traverses all local declarations and permits only the
three standard Lean axioms. The separate replay command above
rechecks proof terms in a fresh kernel.
