# Entropy and tensors

Research notes and Lean proofs by **AxelHu, with Dot**. These are preprints;
the formal statements and the scope of the checks are listed below.

## A rank test for torsion and the gap between abelian and mixed-linear entropy

[Paper (PDF)](papers/rank-gap/paper.pdf) · [LaTeX source](papers/rank-gap/paper.tex) · [Lean entry point](RankGap.lean)

Take three independent uniform elements `a,b,c` of **Z/4Z**. Give eight
observers the outputs

```
 A      B      C       D       E       F        G          H
 a      b      c      a+b     a+c     b+c     a+b+c    (a-b, 2c)
```

The final pair belongs to **one** observer. These 64 equally likely words give
an abelian entropy vector outside the closed cone of subspace ranks over
all fields. The [38-term inequality](RankGap/Functional.lean) is nonnegative
on every field arrangement, every nonnegative mixture, and every limit of
such mixtures. The table above gives **−1 bit**.

The construction answers the strict-containment question of
[Khazaei, §V](https://arxiv.org/abs/2608.09543). Its systematic code gives
a cyclic-ququart stabilizer state outside the quantum linear rank cone and
the closed cone of prime-dimensional stabilizers, addressing
[Song and Cao, Supplementary Note 11](https://arxiv.org/abs/2610.18905v2).
That state uses eight observed parties plus a purifier, **twelve physical
ququarts** in all. A related consequence concerns the functions of placements
in the Gaussian cut formula for abelian codes.

The general rank test in the paper detects the obstruction
`ker(t) ∩ im(t)` to splitting integer multiplication on a finite-length
object. It separates a prime power from arbitrary mixtures of dimensions of
lower valuation. The paper includes a binary-frame construction with
asymptotically `(4 + o(1)) ln(t) / ln ln(t)` observations. No minimal-party
claim is made.

### What Lean verifies

| Declaration | Statement |
| --- | --- |
| [`field_nonneg`](RankGap/Functional.lean) | Universal expanded inequality for finite-dimensional subspaces over division rings. |
| [`witness_gap`](RankGap/Witness.lean) | Exact value −1 on the specified additive maps, via kernel-size computations. |
| [`separation`](RankGap/Cone.lean) | Exclusion from the closed cone of nonnegative mixtures, even across division rings. |
| [`abelian_separation`](RankGap/Abelian.lean) | The separating profile comes from subgroup indices in an abelian group of order 64. |
| [`balanced_field_nonneg`, `balanced_witness_gap`](RankGap/Balancing.lean) | Balancing preserves field validity and the violation. |

The formal coordinates use logarithms of image sizes or kernel indices.
The categorical generalization, compact frames, tensor and stabilizer
applications are proved in the paper, **not** part of the Lean claims.
The Lean proof of the small example does not depend on the Python scripts.

## Sylow coordinates for finite groups, secret sharing and the geometry of code tensors

[Paper (PDF)](papers/group-codes/paper.pdf) · [LaTeX source](papers/group-codes/paper.tex) · [Lean entry point](NormalCodes.lean)

A finite group need not be the direct product of its Sylow subgroups.
There is, nevertheless, a single **bijection** to their product given in
both directions by group words with constants. It takes *every* subgroup
of *every* power containing the diagonal to the product of its intersections
with the corresponding Sylow powers. The bijection need not be a group
homomorphism.

Three consequences:

- The entire diagram of normal quotients of a fixed group splits in sets.
  Every subgroup code becomes a product of its Sylow codes by independent
  permutations of the coordinate alphabets.
- The paper addresses Questions 6.1–6.6 in the author manuscript of
  [Ghasemi et al.](https://doi.org/10.1007/s10623-021-00901-8).
  In particular perfect homomorphic schemes split at any coprime
  factorization of the secret size. This fails for arbitrary coset schemes:
  the multiplication table of the symmetric group on three letters is an
  ideal indecomposable example. Ideal homomorphic schemes for a fixed access
  structure, with pointed table maps, admit a description by finite modules
  over a finitely presented ring.
- We extend the **Gaussian cut formula** in
  [Arithmetic tensor geometry, Appendix A](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  from abelian subgroup codes to all finite group codes over arbitrary
  coefficient fields, and to centrally nilpotent loop codes. Factoring by
  primes and passing through successive central quotients lets us extract
  the wire using only commutative translation families. We do not assert
  this formula for arbitrary coset tensors.

### What Lean verifies

Names below are in `NormalCodes` or its `Sharing` namespace.

| Declarations | Statement |
| --- | --- |
| [`Reflexive.pattern`](NormalCodes/Patterns.lean), [`polynomial`, `all_reflexive`](NormalCodes/Polynomial.lean) | Matching equality patterns, polynomial coordinates and simultaneous splitting of reflexive subpowers. |
| [`natIso`](NormalCodes/Category.lean), [`word_factor`](NormalCodes/Code.lean) | Natural isomorphism on normal quotients and a symbol-by-symbol splitting. |
| [`coprime_split`](NormalCodes/Sharing.lean), [`perfect_iff`, `modified_uncertainty`](NormalCodes/Uncertainty.lean) | Coprime factorization and tests for restriction and quotient on uniform homomorphic tables. |
| [`Ideal.automatic`, `Ideal.criterion`](NormalCodes/Ideal.lean), [`MultiplicationMix.direct`, `not_rectangle`](NormalCodes/Latin.lean) | Additivity of pointed maps, idempotent test and multiplication-table obstruction. |
| [`central_descent`, `Subdirect.subdirect_next`](NormalCodes/Center.lean), [`Chart.endpoint`](NormalCodes/Paths.lean), [`Subdirect.phase`](NormalCodes/Phases.lean) | Central descent and local factorization of a path character for arbitrary path length. |

Lean uses the support formulation of perfectness. For these tables,
uniform coset fibres give the probability interpretation. The optional
normalization on Sylow axes, the categorical classification of ideal
sharing, uniqueness of indecomposable factors, and the spectral, loop and
cone arguments are proved in the paper,
not part of the Lean claims. In particular the spectral arguments use the cited preprints.

## Elementary covers and the operational power of homomorphic network coding

[Paper (PDF)](papers/network-kernels/paper.pdf) · [LaTeX source](papers/network-kernels/paper.tex) · [Lean entry point](NetworkKernels.lean)

Fix an acyclic network with independent sources and ordinary source
demands. If its full source-and-link table is a subgroup up to symbol
bijections, a product of vector-linear codes over prime fields suffices.
It keeps **every source alphabet size**. The support size on every
collection of links becomes a divisor of its original size.

This addresses the network question at the end of
[Khazaei, §V](https://arxiv.org/abs/2608.09543). The homomorphic,
abelian and mixed-linear rate–capacity regions coincide, despite strict
separations of entropy cones. On the
[Chan–Grant networks](https://arxiv.org/abs/0708.4328), being an abelian
entropy profile does not by itself suffice for an abelian network
solution: the eight-observer example above gives a counterexample even
asymptotically. The reduction **does not** preserve general privacy
constraints or apply to arbitrary nonnormal cosets.

### What Lean verifies

All names below are in the `NetworkKernels` namespace.

| Declaration | Statement |
| --- | --- |
| [`elementary_cover`](NetworkKernels/Cover.lean) | A simultaneous divisibility theorem for the normal subgroup lattice of any finite group. |
| [`represent`](NetworkKernels/Representation.lean) | Prime-field kernels retaining all dependencies and all independent determining families. |
| [`Representation.source`, `Representation.encoder`, `Representation.joint`](NetworkKernels/Mixed.lean) | Bijective source coordinates of the required sizes, full-domain linear maps and all joint support divisibilities. |

Graph induction, limiting and probability arguments, prime budgets and
the application of the Chan–Grant duality are given in the paper.

## Forcing entropy profiles by perfect secret sharing

[Paper (PDF)](papers/secret-forcing/paper.pdf) · [LaTeX source](papers/secret-forcing/paper.tex) · [Lean entry point](SecretForcing.lean)

Keeping the same access structure, can a mixed-linear scheme always
match the individual share costs of an abelian scheme? Can abelian
schemes always match homomorphic schemes? **No to both.** These are
the two questions in [Jafari and Khazaei, Problem 6.4 (ePrint)](https://eprint.iacr.org/2019/575).
This also answers the fixed-access question in
[Khazaei, §V](https://arxiv.org/abs/2608.09543).

Two reductions explain why. Access decisions and individual upper
bounds can force the **entire** entropy profile of specified normal
quotients of a finite p-group. A tournament of auxiliary shares then
turns many individual bounds into a single maximum. With a one-bit secret:

- 30 participants suffice for a contribution-vector separation of
  abelian from mixed-linear schemes. For 53 participants the maximum
  information ratio can be 2 for an abelian scheme, versus **at least
  2 + 1/3750** for mixed-linear schemes.
- Applying the same reductions to Khazaei's 16-variable example gives
  strict homomorphic advantages over abelian schemes for both criteria.
  The bounds on the numbers of participants are 1,376 and 34,012
  respectively, not claimed minimal.

### What Lean verifies

Names below are in the `SecretForcing` namespace.

| Declarations | Statement |
| --- | --- |
| [`Tower.force`](SecretForcing/Tower.lean), [`Tower.joint`](SecretForcing/Transfer.lean) | Conditional increments from access and caps, with quantitative error bounds. |
| [`Group.realizes`, `Group.profile`, `Group.transfer`, `Group.rigid`](SecretForcing/Normal.lean) | Normal kernels on a finite p-group times a prime-order dealer, and the forcing theorem on arbitrary lists of normal quotients. |
| [`contribution_gap`, `Amp.separation53`](SecretForcing/Result.lean) | The two explicit gaps against the closed cone of mixtures over division rings, including the finite access and cost checks for the one-bit construction. |

The group statements use kernel indices, with the same elementary
uniform-coset interpretation as above. The general tournament beyond the
three-cycle, removal of unused nodes, the nonnormal variant and the use
of Khazaei's external witness and inequality are in the paper, not Lean.

## Duality changes the optimal information ratio of perfect secret sharing

[Paper (PDF)](papers/guarded-duality/paper.pdf) · [LaTeX source](papers/guarded-duality/paper.tex) · [Lean entry point](GuardedDuality.lean)

**The largest share can have a different optimal cost on dual access
structures, even with exact recovery and exact privacy.** This answers
[Csirmaz, Conjecture 1](https://arxiv.org/abs/1909.13663v2) negatively.
It does **not** settle Conjecture 2 on ideal structures.

One finite connected example attains both its Shannon bound and its
perfect optimum at C = 3,000,000, while even the almost-entropic bound
of its dual is strictly greater than C. Homomorphic schemes also need
strictly more than C for the original example. The example is large:
441,440,588,987,100 participants. It proves existence, not practicality.

The construction tests arbitrary quasi-uniform laws by access decisions
and a single cap. It rounds *conditional* data to words of exactly uniform
digits and prevents different tests from leaking partial information
in combination. The recovered internal entropy profile has bounded
additive error independent of block length; access itself has no error.
Theorem 7 characterizes the minor-stable rank cones that can match the
costs of perfect sharing on every access structure.

### What Lean verifies

Names below are in the `GuardedDuality` namespace.

| Declarations | Statement |
| --- | --- |
| [`Invoice.tight`](GuardedDuality/Tight.lean), [`Spec.recover`](GuardedDuality/Profile.lean) | Exact maximum from two unit roles and charging witnesses, and recovery of a whole joint profile from guarded tests. |
| [`View.read`, `View.hide`](GuardedDuality/View.lean), [`Code`](GuardedDuality/Coding.lean) | Guarded coalitions read or admit coin permutations, given the local digit condition; exact finite tag and interval primitives. |
| [`Witness.back_gap`, `Witness.ing_gap`](GuardedDuality/Witness.lean) | Exact projected factorial sign checks, without floating point. |
| [`Law.normalized`](GuardedDuality/MMRV.lean), [`Normal.conditioned`](GuardedDuality/Normal.lean) | MMRV on contractions of finite entropy profiles from probability weights, and Ingleton for finite normal-quotient contractions. |
| [`strict_gaps`](GuardedDuality/Strict.lean), [`separation`](GuardedDuality/Result.lean) | From a [single scheme's access and price checklist](GuardedDuality/Blueprint.lean), positive uniform gaps against both competitor classes. |

This is not an end-to-end Lean instantiation of the example. The paper
assembles the finite scheme and its checklist across contexts and
tournament helpers, derives its alphabet counts from the type class,
and proves the general cone equivalences.

## Ingleton's inequality for finite groups of nilpotency class at most three

[Paper (PDF)](papers/class-three/paper.pdf) · [LaTeX source](papers/class-three/paper.tex) · [Lean entry point](ClassThree.lean)

Every quadruple of subgroups of a finite group of nilpotency class at
most three satisfies the group Ingleton inequality. The subgroups need
not be normal. This includes class three for **both 2-groups and 3-groups**,
outside the class-less-than-prime range of the Lazard argument. In
particular it covers finite 2-Engel groups, including groups of exponent
three.

At equality every element of the remaining intersection has **two
factorizations** using the four adjacent intersections. This gives a
strict quotient bound: over a quotient with this rigidity property, the
Ingleton ratio is strictly smaller than the order of the nontrivial
kernel. Consequently the inequality also holds for **finite p-groups with
|γ₄(G)| = p**, including certain groups of class four. This does not
settle the general nilpotent or odd-order questions.

The key step is a [character descent](ClassThree/Cut.lean) for a map into
a group of homomorphisms: a cyclic identity on its polar tensor lets
one shrink the range subgroup by a factor of `s` at domain cost at most
`s²`. It works over arbitrary finite abelian groups, avoiding division by
two or three.

### What Lean verifies

The proof is end-to-end. [`ClassThree.ingleton`](ClassThree/Main.lean) assumes
that the third upper central subgroup is the entire finite group and
concludes the literal inequality on subgroup orders. The Lean modules
include [minimality](ClassThree/Reduce.lean), [axis coordinates](ClassThree/Frame.lean),
[the cyclic commutator identity](ClassThree/Triad.lean), [the two-error count](ClassThree/Double.lean)
and [the final bound](ClassThree/Bound.lean). The extension includes
[`equality`](ClassThree/Equality.lean), [`strictLossOfRigid`](ClassThree/Strict.lean)
and [`fourth_prime`](ClassThree/Four.lean). Mathlib's lower central series
starts at index 0, so `lowerCentralSeries G 3` denotes γ₄(G).

## Ingleton's inequality for odd-order abelian-by-cyclic groups

[Paper (PDF)](papers/odd-cyclic/paper.pdf) · [LaTeX source](papers/odd-cyclic/paper.tex) · [Lean entry point](OddCyclic.lean)

Let **G be finite of odd order** with an **abelian normal subgroup N**
and **cyclic quotient G/N**. Every four subgroups satisfy Ingleton.
The extension need not split, the two orders need not be coprime,
and there is no bound on the number of prime divisors of the quotient
order. This does **not** prove Ingleton for all groups of odd order.

The argument starts from an [affine-orbit estimate](https://github.com/gokhanmergen/agentic-information-theory/blob/ede49a3de40119a2ccf2dac7ee7ccd8b96d12223/attempts/ingleton-odd-order-groups/2026-12-08-claude-opus-5-5-unit-span-lemma.md)
in an unrefereed note. We give a direct injection for the required
unit-span inequality. The main step is to charge three separate losses
from projecting intersections against the exact reciprocal factor in
the kernel. In particular **images of intersections need not equal
intersections of images**.

### What Lean verifies

The proof is end-to-end: [`OddCyclic.ingleton`](OddCyclic/Main.lean)
concludes the same literal inequality of subgroup orders as
`ClassThree.ingleton`, under the hypotheses above. The independent
lemmas include [`unitSpan`](OddCyclic/Span.lean), [`affineCard`](OddCyclic/Affine.lean),
[the projection bound and kernel identity](OddCyclic/Costs.lean) and
[the defect comparison](OddCyclic/Comparison.lean). This target reuses
only the elementary order-counting and score modules of `ClassThree`.

## Local triangles and the entries of Ingleton offenders

[Paper (PDF)](papers/local-triple/paper.pdf) · [LaTeX source](papers/local-triple/paper.tex) · [Lean entry point](LocalTriple.lean)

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

### What Lean verifies

The first-entry test is in [Main](LocalTriple/Main.lean), using
[a lift](LocalTriple/Lift.lean) and [a fiber count](LocalTriple/Fiber.lean).
The classification is proved both as a [subgroup lattice and
factorization criterion](LocalTriple/Classification.lean) and as
[the list of exceptions](LocalTriple/List.lean). The latter uses
orders four and six, and order eight with at most one subgroup of order
two, not the names of the small groups. The formalization includes
the general [permutation construction](LocalTriple/Realize.lean)
and the [cyclic family](LocalTriple/Cyclic.lean).
The asymptotic first-entry construction and connection to
the triple product property are proved only in the paper.

## Quadratic obstructions to subgroup triples in two-step groups

[Paper (PDF)](papers/quadratic-tpp/paper.pdf) · [LaTeX source](papers/quadratic-tpp/paper.tex) · [Lean entry point](QuadraticTPP.lean)

Let `X,Y,Z` be subgroups of a finite group `G` of class at most two.
If `xyz=1` has just the trivial solution, put `T=|X||Y||Z|`.
Then **T⁵ divides |G|⁶**, and the square of `T/|G|` is at most the
largest complex irreducible degree. In particular no single subgroup
triple here can beat the third character moment in the Cohn–Umans
test for matrix multiplication. This does not cover arbitrary subsets
or simultaneous triples.

The fifth-power bound is attained over every finite field, with
group order `q⁵` and subgroup orders `q²`. Equality triples can be
classified by quadratic maps. The ratio bound also removes the
exception in [Murthy, §6](https://arxiv.org/abs/2602.15796v3)
for groups with character degrees 1 and p.

Lean proves the [three divisibilities and central-character refinement](QuadraticTPP/Bound.lean),
the [bound by the central-character formula for the third moment](QuadraticTPP/Moment.lean)
and the [matching construction](QuadraticTPP/Sharp.lean).
The core is a [ramification and character selection lemma](QuadraticTPP/Select.lean)
and a [two-copy bound](QuadraticTPP/Width.lean). Translation of the formula
to irreducible degrees, strictness, the fusion-category observation, the
order-p refinement, categorical classification, and extension to multiple
solutions are paper arguments.

## Sharp triple product ratios for cyclic-by-cyclic groups

[Paper (PDF)](papers/digit-tpp/paper.pdf) · [LaTeX source](papers/digit-tpp/paper.tex) · [Lean entry point](DigitTPP.lean)

Given a cyclic normal subgroup of index `r>1`, the supremum of the
subset triple product ratio is **r²**, even with a split cyclic
quotient, and is never attained. This disproves
[Hedtke–Murthy, Conjecture 7.6](https://doi.org/10.1515/gcc-2012-0006)
at index two and [Murthy, Conjecture 5.1](https://arxiv.org/abs/2512.16730v7)
at every prime index. The subgroup theorem of Murthy is unaffected.

There is a [short counterexample](DigitTPP/Compact.lean) with group order
220 and set sizes 10, 8, 4. The general construction encodes rotating
positions in one cyclic group; [signed carries](DigitTPP/Stride.lean)
force [alignment](DigitTPP/Align.lean). Lean verifies the
[construction and sizes](DigitTPP/Bound.lean), [quantitative sharpness](DigitTPP/Sharp.lean),
[a finite penalty in the index bound](DigitTPP/Price.lean) and an
[inversion criterion](DigitTPP/Inversion.lean) proving the 4/3 bound
for generalized dihedral groups. The direct-product and
matrix-multiplication consequences are paper arguments.

## Solvable covers and the two triple product ratios

[Paper (PDF)](papers/power-cover/paper.pdf) · [LaTeX source](papers/power-cover/paper.tex) · [Lean entry point](PowerCover.lean)

Every finite solvable group has a finite cover of the same derived
length with abelian kernel in which **all subgroups of all finite
powers** have subgroup TPP ratio one. A TPP gain from arbitrary
subsets lifts with no loss in the ratio. A marked abelian normal
subgroup can have abelian full preimage; one can even lift all
mark-preserving maps on a finite family [functorially](PowerCover/Natural.lean).

For any fixed solvable quotient of order `r`, the subset ratio can
still approach **r²** with abelian kernel and this hereditary
obstruction. Lean verifies the [finite construction](PowerCover/Sharp.lean),
the [cover theorem](PowerCover/Solvable.lean), and an
[exact criterion](PowerCover/Isoclinism.lean) for a stable cover
with central kernel disjoint from the derived group. The paper adds
the isoclinism and character consequences and a variant of the sharp
index result in nilpotency class at most three.

## Near-tilings and the triple product property

[Paper (PDF)](papers/neumann-gap/paper.pdf) · [LaTeX source](papers/neumann-gap/paper.tex) · [Lean entry point](NeumannGap.lean)

For TPP subset sizes `a,b,c` in a group of order `n`, failure of
`a(b+c) ≤ n` with `b ≥ c ≥ 2` forces both
**n ≥ 1 + b²(c−1)** and **n > (1 + √(b/c))ᶜ**.
These answer the [questions on p. 236 of Neumann (2011)](https://doi.org/10.1112/S1461157010000288):
[all three strengthened inequalities](NeumannGap/Log.lean) hold for
proper triples if `abc ≥ n ln n`, and
[8β(G)² ≤ n³](NeumannGap/Capacity.lean) holds at every order **n ≥ 21**.
This cutoff is exact: the [affine group of order 20](NeumannGap/Example.lean)
realizes (4,4,2). The finite bounds use [weighted transfers](NeumannGap/Flow.lean)
and a [second-neighborhood count](NeumannGap/Cubic.lean), not the
[asymptotic removal bound](https://arxiv.org/abs/2309.03878) or a small-group database.

## Binomial rigidity for tight triple product packings

[Paper (PDF)](papers/flag-packing/paper.pdf) · [LaTeX source](papers/flag-packing/paper.tex) · [Lean entry point](FlagPacking.lean)

At equality in Neumann's packing bound, `n = a(b+c−1)`, the first
size satisfies **a ≥ C(b+c−2,c−1)**. Below twice this threshold
the other two sets are [subgroup cosets](FlagPacking/Near.lean).
At the threshold all three come from [regular actions on pointed
subsets](FlagPacking/Flags.lean); the converse is in
[Action](FlagPacking/Action.lean) and [Converse](FlagPacking/Converse.lean).
A separate [sharp translate bound](FlagPacking/Orbit.lean) identifies when
the first set alone is a coset. For that case and `b ≥ c ≥ 6`, the
minimum is actually **(b+c−2)!/2**. This factorial corollary and the list
of attainable binomial equalities use the external classification of
homogeneous permutation groups and are not Lean claims.

## Matching vectors and the triple product property

[Paper (PDF)](papers/matching-tpp/paper.pdf) · [LaTeX source](papers/matching-tpp/paper.tex) · [Lean entry point](MatchTPP.lean)

For **arbitrary subset triples**, each [product fibre](MatchTPP/Fibre.lean)
gives an affine matching family. Conversely [two marked Heisenberg
axes](MatchTPP/Axes.lean) realize exactly this condition. Fix the
derived group and its conjugation image. The largest ratio up to
order `n` has order **(log n)^D** when the fixed subgroup is an
abelian p-group with cyclic factors of orders `m_i` and
`D = sum(m_i − 1)`. Otherwise it grows faster than every power
of log n but is subpolynomial in n. The [finite prime-power
bounds](MatchTPP/Consequence.lean) also determine the leading term of
the matching-family size. The mixed-characteristic asymptotics use
external results; those and the third character moment comparison
are paper arguments, not part of the formal verification.

## Prices on zero-sum-free sequences and finite differences

[Paper (PDF)](papers/price-digits/paper.pdf) · [LaTeX source](papers/price-digits/paper.tex) · [Lean entry point](PriceDigits.lean) · [Small exact checks](tools/check_prices.py)

Give each allowed label in an abelian p-group any positive price.
A [greedy scan of p-power multiples](PriceDigits/Slots.lean) computes
the [maximum cost](PriceDigits/Optimal.lean) with no nonempty zero sum.
It gives a [unique tiling by bounded sums](PriceDigits/Uniform.lean)
and the [cyclic indices along a flag](PriceDigits/Chain.lean).
For mixed finite differences modulo **p^(b+1)**, the [sharp maximum](PriceDigits/Threshold.lean)
is the same cost **plus b times the largest price times totient of order**
(maximum of the product over nonzero labels). The paper identifies
both convex hulls, computes an exact signed count at the constructed
optimum, gives a short exact sequence rule and describes a filtered
complete intersection. These further consequences are paper arguments.

## Character detection and the triple product property

[Paper (PDF)](papers/character-profile/paper.pdf) · [LaTeX source](papers/character-profile/paper.tex) · [Lean entry point](CharacterProfile.lean) · [Finite checks](tools/check_characters.py)

For bounded derived subgroup and p-primary C = G′ ∩ Z(G), the ordinary
character table determines the subset TPP ratio up to bounded factors.
For each c ≠ 1 in C, take the least degree of a character detecting c.
Maximize the product of one plus its log over zero-sum-free sequences in
C. This is a nonuniform refinement of the matching-vector bound, using
the preceding price theorem. Elementary abelian C needs only a few
Plancherel quantiles.

The degree list does not suffice in general. For each prime p there
are pairs of class-two p-groups with the same types of centre, central
quotient, derived subgroup and abelianization, with isomorphic augmented
group algebras over Z[1/p] preserving inversion, but whose TPP ratios
differ by unbounded factors. This concerns specified group bases, not
different exponents for matrix multiplication.

Lean proves the two-sided finite bounds in terms of probe scales,
including density transfer without splitting, and compares these scales
to row counts of scalar bicharacters. The passage to ordinary irreducible
degrees, quantiles and examples are paper arguments; the finite script
checks spectral bands, orbit counts and small zero-free lengths.

## Prescribing character flags in finite groups

[Paper (PDF)](papers/spectral-flags/paper.pdf) · [LaTeX source](papers/spectral-flags/paper.tex) · [Lean entry point](SpectralFlags.lean) · [Exact scheduler](tools/check_flags.py)

How much information is lost by retaining just the character degrees?
For fixed abelian p-group C = G′ ∩ Z(G) and bounded derived subgroup,
the largest subset TPP ratio gap for equal degree multisets at order
at most X is a power of log X up to constants. We compute the optimal
exponent from C's type partition and its conjugate. It vanishes exactly
for cyclic or elementary abelian C; we give a closed formula in exponent
p². Already for (Z/4)³, three scales give exponent 7/4, versus 1 for
any single cut.

The lower construction realizes arbitrary flags while matching group
algebras over Z[1/p] with augmentation and inversion. Lean covers the
integral second-difference construction, the embeddings, matching the
cyclic log-order spectra at all conductor cutoffs and the numerical
p² schedule bound. Representation theory, the reduction to partitions
and asymptotics are paper proofs. Run `python3 tools/check_flags.py 2 3 2 1`
for type (3,2,1) at p=2, or omit arguments for small cross-checks.

## Catalytic CSS reduction and the signs of graph tensors

[Paper (PDF)](papers/catalytic-codes/paper.pdf) · [LaTeX source](papers/catalytic-codes/paper.tex) · [Lean entry point](CatalyticCodes.lean) · [Exact checks](tools/check_catalytic.py)

For a finite abelian stabilizer state T let C be the unweighted code
on its Pauli labels. Nine copies of T are locally Clifford equivalent
to one T and four C's. This transfers the Gaussian cut formula to
quadratic-phase tensors over arbitrary fields. Some positive power of
T has a nonnegative product basis exactly when no permutation moment
vanishes. On the qubit pentagon T³ ≃ TC but no positive powers of T²
and C match, even by local invertibles.

For graphs of minimum degree two or more and girth at least five,
we recover perfect edge pairings, splittings and polarizations from
the tensors. Applications include exact copy periods on odd cycles
and a growing degree requirement for distinguishing LU orbits.
Lean checks the register and Fourier identities, scalar consequences,
the binary cancellation and algebraic steps in graph reconstruction;
the tensor, positivity and classification theorems are paper proofs.
Run `python3 tools/check_catalytic.py` for the independent finite checks.

## Polynomial replica bounds and the sign problem for qubit stabilizers

[Paper (PDF)](papers/replica-bounds/paper.pdf) · [LaTeX source](papers/replica-bounds/paper.tex) · [Lean entry point](ReplicaBounds.lean) · [Exact checks](tools/check_replica.py)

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

## Seven parties detect polarizations of finite systems

[Paper (PDF)](papers/polar-signs/paper.pdf) · [Source](papers/polar-signs/paper.tex) · [Lean](PolarSigns.lean)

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

## Four copies and the order of catalysts

[Paper (PDF)](papers/four-copies/paper.pdf) · [LaTeX source](papers/four-copies/paper.tex) · [Lean entry point](FourCopies.lean)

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

[Period](FourCopies/Period.lean) and [Sharp](FourCopies/Sharp.lean) formalize
the finite-ring criterion, gcd and period theorem, binary refinement and sharp
example, with [Absolute](FourCopies/Absolute.lean) proving the constructive
four-copy bound in all characteristics. [Cancellation](FourCopies/Cancellation.lean)
handles dominated block cancellation. The category transfer, general catalyst
order, phase evaluation, algorithms and quantum applications are manuscript
arguments. [Exact examples](tools/check_four.py) include 360 dyadic congruence
constructions and eight pentagon permutation tests.

## Wire moments on graph tensors

[Paper (PDF)](papers/wire-moments/paper.pdf) · [LaTeX source](papers/wire-moments/paper.tex) · [Lean entry point](WireMoments.lean)

On a common bounded-degree simple graph with minimum degree two and girth
at least five, LU-inequivalent perfect edge-pairing states can be told
apart by a **single permutation moment on O((log d)²/log log d) copies**,
independently of the number of parties. A failed comparison of two catalysts
has a zero versus nonzero witness of the same order in the first dimension.
For a common symmetric pairing on every edge the sharp worst-case order
under a local dimension cap is logarithmic.

[Printed](WireMoments/Printed.lean) constructs permutations on 3j+2 copies
of a pentagon giving a zero at exactly the j-th dyadic level, for all j ≥ 1.
[Detector](WireMoments/Detector.lean) evaluates the full contraction.
[Wire](WireMoments/Wire.lean), [Needle](WireMoments/Needle.lean),
[Witness](WireMoments/Witness.lean) and [Unramified](WireMoments/Unramified.lean)
cover local identities and algebraic separation lemmas. Global scheduling,
category transfer, classification and determinant bounds are manuscript
arguments. [Wire checks](tools/check_wires.py) compare executable wiring
with raw permutation contractions in 64 binary and ternary examples and
test the first 16 dyadic detectors.

## Dyadic lifting and ordered isometry

[Paper (PDF)](papers/dyadic-lift/paper.pdf) · [LaTeX](papers/dyadic-lift/paper.tex) · [Lean](DyadicLift.lean) · [Finite checks](tools/check_dyadic.py)

Simultaneous congruence of **ordered** matrices over Z/2^s, even singular
ones, admits deterministic polynomial-time decision, construction,
counting and automorphism generators. This includes the ordered
alternating subproblem in [Sun, Theorem 2.1](https://arxiv.org/abs/2611.05920).
The same method works for affine transport of arbitrary ordered quadratic
functions on finite abelian 2-groups, with mixed cyclic orders. It also
handles central extensions with the map on the central kernel
**prescribed**, not unrestricted class-two group isomorphism.

We extend the symmetrized-error method of the characteristic-two
[preprint contributed by Ganz](https://hexagonmath.org/2612.01549v1).
Even when intermediate layers have large exponent, the full attainable
errors after the first lift form additive cosets with a binary obstruction.
Over the 2-adic integers, Smith data give a sharp precision guarantee
and the eventual density of raw congruences, including nonlifting ones.

Lean checks the depth, corner split, exact error-orbit theorem,
double-cover identities and integral chart identities. The algorithm,
complexity, counting and applications are manuscript proofs. Run
`python3 tools/check_dyadic.py` for supplementary checks.

## Sharp characteristic subgroup bounds and polynomial commuting probability

[Paper (PDF)](papers/group-compression/paper.pdf) · [LaTeX](papers/group-compression/paper.tex) · [Lean](GroupCompression.lean) · [Finite checks](tools/check_group_compression.py)

A group with a nilpotent subgroup of class at most d−1 and finite
index n has a characteristic one of index at most n^d. The exponent
is sharp. The same bound works for an outer commutator of weight d
on a normal subgroup, and the codimension analogue holds for algebra
identities. A finite group of commuting probability ε has a subgroup
B of class at most two with [G:B]·|B′| ≤ ε^(−6), or a characteristic
one with product ≤ ε^(−16).

Lean checks filtration speed, binary propagation, the finite normal-input
theorem, the finite nilpotent ambient case, both nilpotent commuting
bounds and the reduction given the Guralnick–Robinson index estimate.
The external group-theory inputs, infinite and nonnormal extensions
outside these cases, entropy, sharpness and separate slots are
manuscript proofs. Run `python3 tools/check_group_compression.py`
for supplementary checks.

## The exact cost of symmetry in multipartite covers

[Paper (PDF)](papers/cyclic-covers/paper.pdf) · [LaTeX](papers/cyclic-covers/paper.tex) · [Lean](CyclicCovers.lean) · [Finite checks](tools/check_cyclic_covers.py)

This answers the question in [Klyachko–Terekhov, Section 4](https://arxiv.org/abs/2602.10849v2).
The ratio of invariant to ordinary vertex cover costs can approach
3/2 on tripartite 3-uniform hypergraphs. More generally its exact
maximum over d-partite hypergraphs and part-preserving actions of
groups of order N is 2N(dL−N+1)/(dL(L+1)), where L = ⌊2(N−1)/d⌋+1.
A cyclic action attains it. We obtain the same integrality gap
against covers of denominator N, using an integer coupling from
products of two-by-two determinants.

Lean verifies the tripartite existence theorem, the finite unit-cost
transversal upper bound and matching cyclic examples, and deterministic
integer multicover rigidity assuming two expansion properties.
The high-girth construction, real and weighted extensions, general
transfer and multilinear application are manuscript arguments. Run
`python3 tools/check_cyclic_covers.py` for supplementary checks.

## Slice rank under field extension: sharp descent and imperfect-field counterexamples

[Paper (PDF)](papers/slice-descent/paper.pdf) · [LaTeX](papers/slice-descent/paper.tex) · [Lean](SliceDescent.lean) · [Finite checks](tools/check_slice_descent.py)

Over one fixed field F₂(t₁,t₂,…) there are trilinear forms of slice rank
8^m whose slice rank over the algebraic closure is at most 3·(27/4)^m.
This disproves the unrestricted forms of
[Adiprasito–Kazhdan–Ziegler, Conjectures 1.7 and 1.16](https://arxiv.org/abs/2102.03659).
The paper gives examples in **every** positive characteristic, including
counterexamples to linear bounds for cubic strength by Birch rank for p > 3.
The perfect-field results are not contradicted.

In any fixed order d ≥ 3 a finite linear descent bound holds precisely in
characteristic zero or at finite p-rank. The sharp constant at p-rank r,
1 ≤ r ≤ d−1, is r!·(d/(r+1))^r. We give exact cover programs for all finite
purely inseparable extensions and a sharp bound for each simple extension
degree, attained over every cyclic Galois extension.

Lean proves the simple-extension bound, its cyclic sharpness, and the
unbounded ratio over the single characteristic-two field. The general
prime, fixed-field classification, geometric and polynomial consequences,
multidimensional coupling and product identities are manuscript proofs.

## Reproduction

Install Lean via elan. The toolchain and mathlib revision are pinned
(Lean 4.29.0). From this directory:

```sh
lake exe cache get
lake build RankGap NormalCodes NetworkKernels SecretForcing GuardedDuality ClassThree OddCyclic LocalTriple QuadraticTPP DigitTPP PowerCover NeumannGap FlagPacking MatchTPP PriceDigits CharacterProfile SpectralFlags CatalyticCodes ReplicaBounds PolarSigns FourCopies WireMoments DyadicLift GroupCompression CyclicCovers SliceDescent
lake env leanchecker -v RankGap
lake env leanchecker -v NormalCodes
lake env leanchecker -v NetworkKernels
lake env leanchecker -v SecretForcing
lake env leanchecker -v GuardedDuality
lake env leanchecker -v ClassThree
lake env leanchecker -v OddCyclic
lake env leanchecker -v LocalTriple
lake env leanchecker -v QuadraticTPP
lake env leanchecker -v DigitTPP
lake env leanchecker -v PowerCover
lake env leanchecker -v NeumannGap
lake env leanchecker -v FlagPacking
lake env leanchecker -v MatchTPP
lake env leanchecker -v PriceDigits
lake env leanchecker -v CharacterProfile
lake env leanchecker -v SpectralFlags
lake env leanchecker -v CatalyticCodes
lake env leanchecker -v ReplicaBounds
lake env leanchecker -v PolarSigns
lake env leanchecker -v FourCopies
lake env leanchecker -v WireMoments
lake env leanchecker -v DyadicLift
lake env leanchecker -v GroupCompression
lake env leanchecker -v CyclicCovers
lake env leanchecker -v SliceDescent
```

The formalized statements were checked with at most the standard axioms
`propext`, `Classical.choice`, and `Quot.sound`.
The scope of formalization varies by paper; see the individual sections above.
For independent exact arithmetic checks of selected examples, run with Python 3.10 or newer
(no dependencies):

```sh
python3 tools/check_rank_gap.py
python3 tools/check_frames.py
python3 tools/check_secret.py
python3 tools/check_guarded.py
python3 tools/check_cyclic.py
```

The first script checks every one of the 256 projections. The exceptional
subset is `GH`: its entropy is 4 bits, whereas the corresponding ranks over
the rationals and the binary field sum to 5. That discrepancy by itself
does not establish separation; the universal inequality is essential.
The second script checks 460 binary frames and 108 prime-power examples.
The third checks all 491,520 conditional access digits for the 15 ordinary
shares, the packet weights, and every step of the three-cycle helper sequence.

The fourth verifies the MMRV gluing identity, both factorial cuts and the
exact participant count in the guarded construction.
The fifth tests the right quotients in the order-220 and order-235296
cyclic examples, inspecting 782 and 1,800,964 pairs respectively.

License: [MIT](LICENSE).
