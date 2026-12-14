<!-- 22 tensors -->
# Wire moments on graph tensors

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/WireMoments.lean) · [Modules](../../formal/WireMoments/) · [Finite checks](../../tools/check_wires.py)

On a common bounded-degree simple graph with minimum degree two and girth
at least five, LU-inequivalent perfect edge-pairing states can be told
apart by a **single permutation moment on O((log d)²/log log d) copies**,
independently of the number of parties. A failed comparison of two catalysts
has a zero versus nonzero witness of the same order in the first dimension.
For a common symmetric pairing on every edge the sharp worst-case order
under a local dimension cap is logarithmic.

[Printed](../../formal/WireMoments/Printed.lean) constructs permutations on 3j+2 copies
of a pentagon giving a zero at exactly the j-th dyadic level, for all j ≥ 1.
[Detector](../../formal/WireMoments/Detector.lean) evaluates the full contraction.
[Wire](../../formal/WireMoments/Wire.lean), [Needle](../../formal/WireMoments/Needle.lean),
[Witness](../../formal/WireMoments/Witness.lean) and [Unramified](../../formal/WireMoments/Unramified.lean)
cover local identities and algebraic separation lemmas. Global scheduling,
category transfer, classification and determinant bounds are manuscript
arguments. [Wire checks](../../tools/check_wires.py) compare executable wiring
with raw permutation contractions in 64 binary and ternary examples and
test the first 16 dyadic detectors.
