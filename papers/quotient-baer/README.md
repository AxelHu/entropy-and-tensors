<!-- 30 descent -->
# Three Baer tests for quotients of commutative rings

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/QuotientBaer.lean) · [Modules](../../formal/QuotientBaer/)

Take all quotients of a commutative ring, including the ring itself.
When is every linear map from an ideal into that quotient given by
multiplication? Bound the generators of the **domain ideal**:

- One suffices for all finite tests: exactly π-regular arithmetical rings.
- Countably many: add countable self-injectivity of the original ring
  and finitely many maximal ideals with nonfield stalks.
- At most ℵ₁: replace “nonfield stalks” by all maximal ideals.
  This already suffices for arbitrary ideals.

After the one-generator tests, the two upgrades require only quotients by
countably generated square-zero ideals and by countable direct sums of
idempotent ideals, respectively. Every infinite orthogonal sequence of
nonzero idempotents in a countably self-injective ring gives an obstruction
at ℵ₁ after quotienting by its sum. In dimension zero the infinite-cardinal
tests coincide with [tensor corner](../layer-criterion/) splitting on a free
plane with that many relations. Unlike [countable generators](../countable-corner/),
finite generators allow certain non-Artinian stalks.

**Formal scope.** See [finite tests](../../formal/QuotientBaer/Principal.lean),
[countable and unrestricted criteria](../../formal/QuotientBaer/Characterization.lean),
[threshold](../../formal/QuotientBaer/Critical.lean),
[orthogonal obstruction](../../formal/QuotientBaer/Corona.lean),
[restricted quotients](../../formal/QuotientBaer/NilWitness.lean)
and [tensor consequences](../../formal/QuotientBaer/Detection.lean).
The formalization uses the multiplier property on ideals.
The dual-number product, the Hahn example and the classical terminology
are manuscript arguments. See [dependency notes](../dependencies.md).
