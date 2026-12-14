<!-- 05 entropy -->
# Duality changes the optimal information ratio of perfect secret sharing

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/GuardedDuality.lean) · [Modules](../../formal/GuardedDuality/) · [Finite checks](../../tools/check_guarded.py)

**The largest share can have a different optimal cost on dual access
structures, even with exact recovery and exact privacy.** This answers
[Csirmaz, Conjecture 1](https://arxiv.org/abs/1909.13663v2) negatively.
It does **not** settle Conjecture 2 on ideal structures.

One finite connected example attains both its Shannon bound and its
perfect optimum at C = 3,000,000, while even the almost-entropic bound
of its dual is strictly greater than C. Homomorphic schemes also need
strictly more than C for the original example. The example is large:
441,440,588,987,100 participants. It proves existence, not practicality.

The construction tests arbitrary quasi-uniform laws by access decisions
and a single cap. It rounds *conditional* data to words of exactly uniform
digits and prevents different tests from leaking partial information
in combination. The recovered internal entropy profile has bounded
additive error independent of block length; access itself has no error.
Theorem 7 characterizes the minor-stable rank cones that can match the
costs of perfect sharing on every access structure.

## What Lean verifies

Names below are in the `GuardedDuality` namespace.

| Declarations | Statement |
| --- | --- |
| [`Invoice.tight`](../../formal/GuardedDuality/Tight.lean), [`Spec.recover`](../../formal/GuardedDuality/Profile.lean) | Exact maximum from two unit roles and charging witnesses, and recovery of a whole joint profile from guarded tests. |
| [`View.read`, `View.hide`](../../formal/GuardedDuality/View.lean), [`Code`](../../formal/GuardedDuality/Coding.lean) | Guarded coalitions read or admit coin permutations, given the local digit condition; exact finite tag and interval primitives. |
| [`Witness.back_gap`, `Witness.ing_gap`](../../formal/GuardedDuality/Witness.lean) | Exact projected factorial sign checks, without floating point. |
| [`Law.normalized`](../../formal/GuardedDuality/MMRV.lean), [`Normal.conditioned`](../../formal/GuardedDuality/Normal.lean) | MMRV on contractions of finite entropy profiles from probability weights, and Ingleton for finite normal-quotient contractions. |
| [`strict_gaps`](../../formal/GuardedDuality/Strict.lean), [`separation`](../../formal/GuardedDuality/Result.lean) | From a [single scheme's access and price checklist](../../formal/GuardedDuality/Blueprint.lean), positive uniform gaps against both competitor classes. |
| [`Chart.realizes`](../../formal/GuardedDuality/Actual.lean), [`Panel.Finished.achieve`](../../formal/GuardedDuality/Finished.lean), [`Source.reduction`](../../formal/GuardedDuality/Reduction.lean) | Assembly of the finite scheme, access for all coalitions, padding, connectedness, alphabet and Shannon bounds from group index data. These names are under `Channel`. |
| [`counterexample`](../../formal/GuardedDuality/Counterexample.lean) | Instantiates those data with 20,000 permutation coordinates and proves `Channel.Achievable 128 3000000` without any hypotheses. |

The [statement](../../formal/GuardedDuality/Actual.lean) quantifies over
a finite scheme. Each [private coalition](../../formal/GuardedDuality/Channel.lean)
admits a coin permutation for every pair of secrets. The
[cost bounds](../../formal/GuardedDuality/Boundary.lean) include a uniform
positive gap for normal quotients on the original structure and for the
closure of scaled finite entropy profiles on the dual.

The general quasi-uniform transfer, Theorem 7, other cost conventions
and participant count are outside that Lean statement. The Python
script counts participants for the presentation in the paper.
