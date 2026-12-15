<!-- 67 laws -->
# The marked true complexity of linear forms

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/MarkedComplexity.lean) · [Modules](../../formal/MarkedComplexity/)

Take all binary subset sums in six variables of sizes 1, 4, 5 and 6.
Mark the sum of size 6. Its tensor square is outside the span of
the others, yet the full average can be **one** while the marked
$\mathrm U^2$ norm tends to **zero**. The correct norm for this
example is $\mathrm U^3$, with constant one and exponent one.

This disproves [Manners, Conjecture 1.1.7](https://arxiv.org/abs/2109.05731v1).
The other 27 forms also give counterexamples to Conjectures 7.2.1
and 7.4.1 there. The first of these two tests exact identities on
one copy; the example distinguishes one copy from three. A second
example refutes even the proposed variant testing **all** block
lengths: every exact circle-valued identity at the input extends to
the output, but a two-copy identity with values in the two-element
group does not.

For the general qualitative question, multiply the readouts after
Teichmüller lifting and check coordinate isolation over a finite ring.
At marked tensor threshold one, the largest binary true threshold
in $d\ge 2$ variables is $\lfloor(d+2)/4\rfloor$, and 28 forms are
necessary for any binary gap. There are linear gaps at every fixed
prime. We do not obtain power estimates at the corrected threshold
in general.

**Formal scope.** Lean proves all three disproofs. See
[Counterexample](../../formal/MarkedComplexity/Counterexample.lean),
[Teams](../../formal/MarkedComplexity/Teams.lean),
[Bold](../../formal/MarkedComplexity/Bold.lean) and
[Convolution](../../formal/MarkedComplexity/Convolution.lean).
[AllBlocks](../../formal/MarkedComplexity/AllBlocks.lean) includes
the stronger variant, for every block length over the actual circle.
For the last two, [Sound](../../formal/MarkedComplexity/Sound.lean)
proves exact phase preservation for a relaxation of the syntactic
rules, without needing the analytic implication. The general
criterion, sharp extremal statements and odd-prime constructions
are manuscript arguments. See [external inputs](../dependencies.md)
for the important distinction between the published and preprint
versions of Hatami–Hatami–Lovett.
