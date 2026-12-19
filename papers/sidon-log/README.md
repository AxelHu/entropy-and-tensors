<!-- 128 arithmetic -->
# Infinite Sidon sequences at the Ruzsa exponent in the integers and in the primes

[Paper (PDF)](paper.pdf) • [LaTeX](paper.tex) · [Lean library](../../formal/SidonLog.lean) · [Audit](Audit.lean)

We construct two computable infinite Sidon sets, with the following counting functions up to constant factors:

- in the positive integers, $x^{\sqrt{2}-1}/(\log x)^{7\sqrt{2}-9}$;
- entirely in the primes, $x^{\sqrt{2}-1}/(\log x)^{13\sqrt{2}-17}$.

This improves on the prime lower exponent $2/5$ given in [MathOverflow question 518055](https://mathoverflow.net/questions/518055/on-sidon-sets-of-primes), but does **not** achieve the exponent $1/2-o(1)$ asked for in [Erdős problem 39](https://www.erdosproblems.com/39).

In the second construction one translates whole levels and screens for prime values **before** deleting collisions. A single surviving point costs one logarithm but four surviving points give four powers of saving. A weighted multiplicative Fourier estimate controls the losses from exceptional spacings; a conditional expectation argument lets one select shifts in order while accounting for their cost to future levels.

The proof uses the prime number theorem in arithmetic progressions (Siegel–Walfisz), not RH. No priority claim is made.

## Verification

**Selected results, not an end-to-end proof.** Lean verifies the single-stage deterministic choice in Section 5 for arbitrary finite families, with both risk thresholds, including zero tolerances. It now proves existence of a single sequence of good shifts meeting
both tests at every scale, from the expected risks and the incident
budget. The budget may control an infinite collection of tests because
only finitely many failed tests would be needed to exclude a finite set
of candidate shifts. It also checks the choice of prescribed layer sizes
after deleting collision witnesses, and that their union is infinite
and Sidon. The finite compatible base-five logarithms in Section 2
are checked, including the exact order, uniqueness, reduction and
oddness. The least powers of three, their size and divisibility
bounds, the uniqueness of the encoded representative and its two
congruences, and the early collision tests in Section 2 are also
checked. These tests eliminate nontrivial same-level collisions,
force the largest level onto both sides, and force unequal lower
levels to differ by a factor of at least five. Lean now also checks
the matched-level candidate congruence, its size cutoff, the injective
marker-residue index and the strict valuation cutoff. Given realized
encoded layers of the prescribed sizes, [GrowthStatement.lean](GrowthStatement.lean)
derives both logarithmic exponents and the two-sided count for every
sufficiently large cutoff. The sieve, character-sum estimates, analytic
bounds producing the input risks, realization and complexity remain
manuscript arguments.

From the repository root, with the pinned Mathlib cache:

~~~sh
lake build SidonLog
lake env lean -t0 -DwarningAsError=true papers/sidon-log/LogStatement.lean
lake env lean -t0 -DwarningAsError=true papers/sidon-log/GrowthStatement.lean
lake env leanchecker --fresh SidonLog
lake env lean -t0 -DwarningAsError=true papers/sidon-log/Audit.lean
~~~
