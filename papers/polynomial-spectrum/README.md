<!-- 44 descent -->
# Exact finite models for polynomial laws and systems of equations

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PolynomialSpectrum.lean) · [Modules](../../formal/PolynomialSpectrum/)

Fix a degree bound d. How often can a system of equations on a finite
abelian group hold? The group, the output groups and the number of
equations can all vary. Degree is defined by vanishing of (d+1)-fold
additive differences.

**Exact realization.** Every limit of these probabilities is attained
by a finite system with the same degree bound. With a fixed finite
target the same is true of the entire distribution of a polynomial.
There is also a joint version: take any fixed number of systems on
the same input and keep the bit saying whether each system holds.

**Decisions.** A small affine restriction can be required to have
error below a prescribed function of the size of the restriction
itself. This gives a finite algorithm for deciding equality to a
given rational probability, and even feasibility of weak polynomial
inequalities on joint bit probabilities. The algorithm is not designed
for efficiency. Over any fixed finite field, ordinary polynomial systems
satisfy the same results. In particular one can decide whether a given
relative weight occurs in any Reed–Muller code of a given degree over
that field, with the number of variables unrestricted.

**Sharp ranks.** For d ≥ 1 the last nonempty Cantor–Bendixson derivative
of the solution probabilities is {0} at stage ω^(d−1). A disjunction
of m systems has last stage ω^(d−1) · m. A recursion gives the precise
multiplier for any fixed Boolean combination. The probabilities need
not be well ordered in decreasing order. For d ≥ 2 and fixed finite
target A, the last stage for the entire distribution or its mass at
zero is ω^(d−2) · Ω(|A|), counting prime factors with multiplicity.

**Formal scope.** Lean proves the [qualitative inverse theorem](../../formal/PolynomialSpectrum/Inverse.lean),
[marked sequence version](../../formal/PolynomialSpectrum/Strong.lean),
[finite restriction theorem](../../formal/PolynomialSpectrum/FiniteModel.lean)
and [adaptive tolerances](../../formal/PolynomialSpectrum/Adaptive.lean)
for bounded-exponent groups with one vertical block, then
[fixed-target closedness](../../formal/PolynomialSpectrum/Closed.lean)
on all inputs. It proves the [exponent bound](../../formal/PolynomialSpectrum/Exponent.lean)
and [closedness, rationality and exact rank](../../formal/PolynomialSpectrum/MassClosed.lean)
for arbitrary systems taken one bit at a time, the
[stabilizer upper bound](../../formal/PolynomialSpectrum/Upper.lean),
[fixed-target last derivatives](../../formal/PolynomialSpectrum/Last.lean)
and [faithful phase results](../../formal/PolynomialSpectrum/Phases.lean).
The sharpness arguments use [the bias spectrum](../bias-spectrum/)
and [primitive coordinates](../primitive-inverse/).

The effective bounds and decision algorithms, finite-ring and ordinary
finite-field refinements, several separate vertical blocks, joint and
Boolean statements beyond a single zero test, split-stabilizer lower
bound and nonfaithful character refinement are manuscript arguments.
