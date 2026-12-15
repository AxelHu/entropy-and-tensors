<!-- 69 laws -->
# Elimination versus iterated Cauchy–Schwarz

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/CircuitProof.lean) · [Modules](../../formal/CircuitProof/)

Start with three bits constrained to sum to zero. Ask for four bits
constrained to sum to zero, tracking the first three to the original
slots and leaving the fourth free. Eliminating a single common term
between two proofs suffices. No ordinary sequence of morphism and
Cauchy–Schwarz steps works, however long. This disproves
[Manners, Conjecture 7.3.2](https://arxiv.org/abs/2109.05731v1);
the associated analytic inequality **does** hold, with best exponent
$1/3$ for this request.

For any circuit input with at least three slots, the extended proof
test is a single balance condition. Ordinary derivability asks for a
partition into separately balanced pieces with a colour constraint.
It is NP-complete even for a fixed three-slot input, total positive
tracking and pairwise nonproportional nonzero scalar outputs, promised
to pass the extended test.

For general inputs the extended rules have a finite integer
presentation. Applied to a Gowers cube tracked to one marked form,
they characterize the [qualitative marked threshold](../marked-complexity/).
This does not give a power estimate for arbitrary marked systems.

**Formal scope.** The
[separation](../../formal/CircuitProof/Balance.lean) and both
[ordinary](../../formal/CircuitProof/Classification.lean) and
[extended](../../formal/CircuitProof/Balance.lean) criteria are checked
for scalar binary targets with a common zero. Intermediate maps are
allowed to be arbitrary set maps, so the negative results exclude
linear proofs as well. The positive constructions use only linear
maps for linear data, as explained in the manuscript. The
[graph reduction](../../formal/CircuitProof/Reduction.lean) proves
the equivalence for four input slots over the binary field.
The classifications over other fields, complexity and step counts,
the three-slot reduction, Fourier bounds and general integer test are
manuscript arguments.
