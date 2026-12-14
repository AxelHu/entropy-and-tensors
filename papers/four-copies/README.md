<!-- 21 tensors -->
# Four copies and the order of catalysts

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/FourCopies.lean) · [Modules](../../formal/FourCopies/) · [Finite checks](../../tools/check_four.py)

In an additive dagger category with finite morphism groups and orthogonal
sums, if the same positive number of copies of two objects are isometric,
**four copies suffice**. This is sharp already on lines over Z/4Z.
The existence test is ordinary isomorphism and mutual representation
modulo additive traces. The same one-way linear test classifies which
catalysts can replace which others, in categories with the indicated twists.

For stabilizer codes this gives a common-power criterion and exact catalyst
order for party-local Clifford operations. For perfect edge-pairing states
on a fixed simple graph of minimum degree two and girth at least five,
it compares two catalysts under **local unitaries even on arbitrary tests**.
The pentagon already contains an infinite antichain.

[Period](../../formal/FourCopies/Period.lean) and [Sharp](../../formal/FourCopies/Sharp.lean) formalize
the finite-ring criterion, gcd and period theorem, binary refinement and sharp
example, with [Absolute](../../formal/FourCopies/Absolute.lean) proving the constructive
four-copy bound in all characteristics. [Cancellation](../../formal/FourCopies/Cancellation.lean)
handles dominated block cancellation. The category transfer, general catalyst
order, phase evaluation, algorithms and quantum applications are manuscript
arguments. [Exact examples](../../tools/check_four.py) include 360 dyadic congruence
constructions and eight pentagon permutation tests.
