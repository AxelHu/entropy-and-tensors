<!-- 29 descent -->
# Countable tensor corners and the first uncountable threshold

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CountableCorner.lean) · [Modules](../../formal/CountableCorner/)

A presentation gives two ways to apply the quotient map to a tensor
square, one per slot. When does the joint image split off? For a
countable set of generators the answer depends on the number of
relations, with a strict jump in ZFC.

- Countably many relations: countable self-injectivity, and a
  principal nilradical containing only finitely many ideals.
  Equivalently, countable self-injectivity together with density of
  small endomorphisms on all countably presented modules, or together
  with decomposition of those modules into cyclic summands.
- At most ℵ₁ relations: already the unrestricted case, an Artinian
  principal ideal ring. Only a free plane needs the extra relations.
  A countable product of copies of any field separates the two tests.

The two-slot condition controls the [scalar-layer decomposition](../layer-criterion/)
in every finite arity for countably presented labels, with arbitrary
input modules and target. A directed Luzin gap forces the jump.

**Formal scope.** See [intrinsic](../../formal/CountableCorner/Exact.lean),
[density](../../formal/CountableCorner/Approximation.lean),
[cyclic decomposition](../../formal/CountableCorner/CyclicSum.lean),
[local equivalence and finite arity](../../formal/CountableCorner/Complete.lean),
[first uncountable bound](../../formal/CountableCorner/Threshold.lean)
and [strictness](../../formal/CountableCorner/Strict.lean).
Direct sums are expressed via a spanning family with linear coordinate
projections. The unrestricted condition is formalized as arithmeticity
with DCC on principal ideals. Its classical terminology and the
nonisolated exceptional point example are manuscript arguments.
See [dependency notes](../dependencies.md).
