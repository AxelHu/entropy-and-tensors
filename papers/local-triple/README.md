<!-- 08 groups -->
# Local triangles and the entries of Ingleton offenders

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/LocalTriple.lean) · [Modules](../../formal/LocalTriple/)

**Neither of the first two entries of an Ingleton offender can be
abelian.** This answers part (iii) of the concluding questions in
[Craven's journal article](https://doi.org/10.1007/s00013-026-02308-0).
In fact no two of the three intersections inside the first entry can
permute as subgroups. A quantitative version counts product-one triples.

The third and fourth roles admit a **complete classification**.
A finite group can appear in the third position of an offender in
some finite ambient group precisely when it is **not** on this list:

- the trivial group or a cyclic group of prime-power order;
- the Klein four-group or the quaternion group of order eight;
- either group of order six.

The construction uses two coset spaces and one transposition. In
particular, this is not an answer to the odd-order or nilpotent
**ambient** group questions. The journal article already records
a cyclic third entry of order ten in S₁₁; the family here starts in S₇.

## What Lean verifies

The first-entry test is in [Main](../../formal/LocalTriple/Main.lean), using
[a lift](../../formal/LocalTriple/Lift.lean) and [a fiber count](../../formal/LocalTriple/Fiber.lean).
The classification is proved both as a [subgroup lattice and
factorization criterion](../../formal/LocalTriple/Classification.lean) and as
[the list of exceptions](../../formal/LocalTriple/List.lean). The latter uses
orders four and six, and order eight with at most one subgroup of order
two, not the names of the small groups. The formalization includes
the general [permutation construction](../../formal/LocalTriple/Realize.lean)
and the [cyclic family](../../formal/LocalTriple/Cyclic.lean).
The asymptotic first-entry construction and connection to
the triple product property are proved only in the paper.
