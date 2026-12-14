<!-- 19 tensors -->
# Polynomial replica bounds and the sign problem for qubit stabilizers

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ReplicaBounds.lean) · [Modules](../../formal/ReplicaBounds/) · [Finite checks](../../tools/check_replica.py)

On n labelled qubits we find a distinguishing permutation moment of
order O(n³) for any two locally inequivalent stabilizer states, or a
product unitary relating them, in polynomial time. The separator can be
straightened to a binary nullity test. For every r ≥ 2 an explicit pair
on 2r²+r−1 qubits first differs at order r+1.

A nonnegative product basis exists exactly on the local-unitary orbits
of CSS states. Grouping copies by site gives three possibilities for
the powers admitting such a basis: all, even only, or none. The results
extend to stabilizer code projectors.

Lean proves the direct-anchor dichotomy and the general delayed-family
rank obstruction, and verifies the local contraction, Walsh, phase,
cost and cancellation lemmas. The full invariant and classification
theorems are paper proofs. Run `python3 tools/check_replica.py` for
the finite checks including the hexacode and delays through r=20.
