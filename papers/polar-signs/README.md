<!-- 20 tensors -->
# Seven parties detect polarizations of finite systems

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PolarSigns.lean) · [Modules](../../formal/PolarSigns/) · [Finite checks](../../tools/check_polar.py)

Given a stabilizer code on arbitrary finite abelian alphabets, which
grouped powers admit a party-local Clifford conversion to CSS?
A single linear equation decides whether **any** power works. The
answer set is empty or precisely the multiples of 1, 2 or 4. Testing
only the ring modulo its radical can miss a binary quadratic obstruction.

A fully faithful additive encoding on a fixed seven-vertex graph
turns this question into arbitrary local-unitary nonnegativity of
a pure state, preserving all copy numbers and identifying code
isometries with graph isometries. Every finite ring with involution
occurs, and seven is minimal under the graph hypotheses.

Lean checks the cubic lifting and four-copy theorem, parameter and
splitting lemmas, and the algebraic components of the encoding.
The complete classification, graph and algorithmic conclusions are
paper proofs. Run `python3 tools/check_polar.py` for independent
finite checks.
