<!-- 35 descent -->
# The bias spectrum of multilinear maps of finite abelian groups

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/BiasSpectrum.lean) · [Modules](../../formal/BiasSpectrum/)

The bias of a multilinear phase is the probability that, after fixing
all but the last input uniformly at random, the resulting character is
trivial. What can happen as the groups and maps vary?

We answer all three parts of [Eberhard's Problem 4.3](https://arxiv.org/pdf/2108.01580#page=12).
For $k\ge 2$ inputs the biases have **only rational limit points**,
are **well ordered in decreasing order**, and have Cantor–Bendixson
rank $\alpha=\omega^{k-2}$. The derivative at $\alpha$ consists
only of zero. In particular the rank for four inputs is $\omega^2$.
The order type of the biases themselves is $\omega^\alpha$.

For a fixed finite abelian target $A$, the closed space of output
distributions consists exactly of laws of partition forms on independent
uniform variables indexed by nonempty subsets of the input positions.
A law survives $\alpha\cdot j$ derivatives exactly when the order of its
translation stabilizer has at least $j$ prime factors, with multiplicity.
The same last derivative index $\alpha\cdot\Omega(|A|)$ governs both
the probability of zero and the probability that two independent
evaluations agree.

**Formal scope.** Lean proves the [three answers](../../formal/BiasSpectrum.lean),
[description of the closure](../../formal/BiasSpectrum/Sampling.lean),
[stabilizer formula](../../formal/BiasSpectrum/Threshold.lean),
[last distribution derivative](../../formal/BiasSpectrum/Fixed.lean)
and [last derivative for Fourier moments](../../formal/BiasSpectrum/Moments.lean),
including the zero and collision interpretations. The upper bounds and
closure description take the published prime-field partition-rank
inverse theorem of [Janzer](https://arxiv.org/abs/1902.11207)
and [Milićević](https://arxiv.org/abs/1902.09830) as an **explicit
hypothesis** [`FieldInverse`](../../formal/BiasSpectrum/Field.lean),
not an axiom or a formalization of that theorem. The lower bounds,
[common conductor](../../formal/BiasSpectrum/Conductor.lean) and
realization of independent laws do not need it.

**Update.** [Primitive coordinates](../primitive-inverse/) now
[proves this qualitative input](../../formal/PrimitiveInverse/Inverse.lean)
in Lean. Its [root theorems](../../formal/PrimitiveInverse.lean)
give all three answers and the distribution and moment results
without an external rank hypothesis.

The formalization uses Fourier coordinates and joint additivity in
each incidence block. The equivalences of presentation, ordinal order
types, within-block corollary and remarks on multiaffine phases are
manuscript arguments. See the [dependency notes](../dependencies.md).
