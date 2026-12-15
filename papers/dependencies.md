# Mathematical dependencies

[Paper index](README.md) · [Lean imports and manuscript citations](../formal/README.md)

These notes concern dependencies that affect more than one result, or where
a missing hypothesis could change a conclusion. They are **not** a claim that
every external theorem was independently proved. Numbers refer to the
[paper index](README.md). Each paper's own notes identify the scope of its
formalization.

## Entropy and sharing

- [01](rank-gap/) supplies a universal rank inequality and a torsion
  example. The separation used in [04](secret-forcing/) does not depend
  on the stabilizer or spectral interpretation of that example.
- [02](group-codes/) and [04](secret-forcing/) also use
  [Khazaei, Theorem 8 and Proposition 10](https://arxiv.org/abs/2608.09543v1).
  The abelian inequality, including the closed-cone step, is
  [formalized](../formal/SecretForcing/SixCrossCone.lean). The
  [independent witness check](../tools/check_six_cross.py) is different:
  it reconstructs normal closures in a specific nonabelian group and
  obtains 12 and 11 for the binary logarithms of the two orders
  on the left of the violated conditional-entropy test.
- [03](network-kernels/) uses the independent-source, zero-error setting of
  [Chan and Grant](https://arxiv.org/abs/0708.4328). The product of codes
  over different fields is a separate construction. Matching rates does
  not promise privacy.
- [05](guarded-duality/) reuses the idea of charging helpers from 04.
  Its example uses different access tests, an explicit type class,
  and the MMRV inequality, **not** Khazaei's group example.
  The [Lean counterexample](../formal/GuardedDuality/Counterexample.lean)
  includes its own finite construction and MMRV proof. It does not assume
  the general cone equivalences of the paper.
- [47](exterior-sieve/) proves the upper exponent for the site law
  in Lean for fixed q, k and m. No exterior stability or moment
  theorem from [Methawisal](https://arxiv.org/abs/2609.14340) is
  needed as an input. The sharper signed pencil correction and
  the two Poisson comparisons are derived in the manuscript.
- [49](factorial-threshold/) reuses finite linear algebra from
  [47](exterior-sieve/), not its total variation bound.
  The two exterior family bounds, the ambient-dimension-free
  rank-layer estimate, compression and the scalar inequality are
  formalized. The probability, asymptotics and global tuple counts
  are manuscript arguments. For divergence beyond the transition
  the paper recalls the construction of
  [Methawisal, Proposition 6.11](https://arxiv.org/abs/2609.14340).
- [51](factorial-window/) strengthens the threshold estimate at
  the endpoint. It uses the backbone analysis and weak witness
  lemma of [49](factorial-threshold/). The finite rank gains,
  packet estimates and two-width bound have Lean proofs;
  the global enumeration and asymptotics are on paper.
- [53](exterior-entropy/) imports the linear inequality from
  [49](factorial-threshold/) and finite-dimensional lemmas from
  [51](factorial-window/). Its uniform lower bound, including
  the asymptotic quantifiers, is formalized. The constructions,
  the explicit rate and the bounded-witness extension beyond
  the projection estimate are on paper.
- [55](second-transition/) uses the pair-support and extension
  estimates of [49](factorial-threshold/) and the bounded-witness
  corollary of [53](exterior-entropy/). Lean proves the finite
  optimization, strict margin, quantitative stability, and an
  exterior counting step with coordinate data; the full rates
  and common-core theorem are manuscript arguments.
- [57](bilinear-moments/) uses the stopping principle of
  [47](exterior-sieve/) for the whole-set comparison. The
  separate moment proof uses a filtration of linear relations.
  Lean proves the explicit finite tableau bound, the profile
  debit and the row and off-diagonal dimension losses. The
  cubic refinement, probability estimates and asymptotic
  formulas are manuscript arguments.
- [59](bilinear-explosion/) uses the relation filtration and
  prolongation estimate of [57](bilinear-moments/). Its new
  formal results include a simultaneous rank witness from
  row budgets, a rank-density lemma and the variational bound
  from the normalized profile inequalities. The translation
  to counts, moments and tails is in the paper.
- [61](bilinear-tails/) uses the moment counts of
  [57](bilinear-moments/) and the profile estimates and saddle window
  of [59](bilinear-explosion/). New finite rank bounds and profile
  inequalities are formalized; the Ramsey and tail arguments are
  in the manuscript.
- [62](padic-overlap/) uses a finite prediction-error estimate for
  p-adic digits. Its proof does not assume a real exact-overlap theorem.
  For general stationary ergodic sources the manuscript requires a
  common digit dictionary; the finite-order Markov result does not.
  The below-one formula with variable algebraic multipliers uses the
  common sign condition (S). The dimension and flag results are
  manuscript arguments, not Lean statements.
- [63](bilinear-bulk/) uses the untruncated counts of
  [57](bilinear-moments/), the dual witness estimate of
  [59](bilinear-explosion/) and the near-free and tail estimates of
  [61](bilinear-tails/). Lean verifies finite rank and scalar bounds;
  transfer to weak limits is a manuscript proof. Agreement through
  finitely many orders does not establish scalar Poisson convergence.
- [64](real-overlap/) reuses finite-law definitions from [62](padic-overlap/).
  Lean proves the real threshold integral, the multiplicity bound and
  a finite sampling obstruction given the scale-overlap bound. The
  manuscript uses Feng and Hu for exact dimensionality and Feng for
  average contraction; its dynamical and limiting arguments are not
  consequences of the Lean statements alone.
- [66](diagonal-overlap/) uses the threshold idea from Kittle and
  Kogler and the coding dimension theorem of Feng and Hu. Lean checks
  absolute-window disjoint sampling and the second moment from the
  stated test bounds, conditional factorization under adaptive reveal,
  the lattice saturation deduction and the diagonal invariant-space
  lemma. A [standalone audit](diagonal-overlap/Audit.lean) checks
  the axioms of all declarations in the local import closure. The
  analytic estimates, saturation criterion and dimension formulas
  are manuscript arguments in this paper. For the diagonal
  case of Theorem 1.1, see the full proof in [70](diagonal-dimension/).
- [68](affine-overlap/) extends the zero-linear-entropy setting
  to noncommuting affine maps. The proof uses Feng for the
  dimension formula. Lean checks the actual-word matrix basis,
  ball and pair budgets and the guard estimate; an
  [audit](affine-overlap/Audit.lean) tracks the local import
  closure. The information and dimension formulas, including
  induction on a Markov graph, are manuscript arguments.
- [70](diagonal-dimension/) proves the signed diagonal formula
  of [66](diagonal-overlap/), Theorem 1.1, by a finite-scale
  argument in Lean, including the local and Hausdorff dimensions.
  It uses finite estimates from [62](padic-overlap/),
  [64](real-overlap/), [66](diagonal-overlap/) and
  [68](affine-overlap/); the earlier dynamical arguments are
  not assumed. See the [standalone statement](diagonal-dimension/Statement.lean)
  of the no-exact-overlap corollary and the
  [axiom audit](diagonal-dimension/Audit.lean).
- [72](similarity-overlap/) uses finite estimates from
  [62](padic-overlap/), [66](diagonal-overlap/) and
  [70](diagonal-dimension/). Its [audit](similarity-overlap/Audit.lean)
  covers the finite list tests, entropy budget and annulus count,
  not the geometric hypotheses or the dimension formula. The slice
  corollary uses [Hochman, Theorem 6.13](https://arxiv.org/pdf/1503.09043#page=82)
  on conservation of dimension for invariant projections.
- [74](similarity-dimension/) proves Theorem 1.1 of
  [72](similarity-overlap/) end to end in Lean by a finite-word
  argument, including the rotation estimates, fixed-point law,
  almost sure local dimension and Hausdorff dimension conclusions.
  It uses finite results from earlier libraries, not an external
  exact-dimensionality or Lie group structure theorem. See the
  [statement](similarity-dimension/Statement.lean) and the
  [audit](similarity-dimension/Audit.lean) of all 459 local modules
  in its import closure.
- [75](fixed-slices/) uses [74](similarity-dimension/) and
  auxiliary results of [76](similarity-slices/), not a supposition
  that the similarity-weighted measure has full dimension. The
  stronger form suggested after Hochman's Conjecture 1.3, the
  compact all-fibres witness and the sharp parameter dimension
  are proved in Lean. Its [audit](fixed-slices/Audit.lean) includes
  53 new modules and the full 484-module local closure from 76.
- [76](similarity-slices/) builds on [74](similarity-dimension/)
  to prove the attractor trichotomy of [72](similarity-overlap/)
  end to end in Lean. Heavy exact quotient labels and simultaneous
  ball comparisons give full slices without importing a dimension
  conservation theorem. Its [audit](similarity-slices/Audit.lean)
  includes the 459 modules from 74 and 25 further modules.
- [77](critical-slices/) imports [75](fixed-slices/) and proves the
  critical projection criterion for all linear subspaces, including
  the uniform gap and one carrier attaining all critical prices.
  Its [audit](critical-slices/Audit.lean) adds 48 modules to the 537
  from 75. The nonlinear consequence and planar sharpness example
  are manuscript arguments.
- [78](additive-growth/) proves one-sided finite power growth, the
  metric criterion for avoiding approximate arithmetic progressions
  and the uniform many-summand estimate in Lean, using mathlib's
  Petridis inequality. Its [audit](additive-growth/Audit.lean)
  checks all 23 modules. The box-dimension consequences and entropy
  counterexample are manuscript arguments.
- [80](affine-embeddings/) uses the uniform many-summand estimate of
  [78](additive-growth/) to prove the ratio constraint on nonconstant
  affine images in strongly separated targets. Its
  [audit](affine-embeddings/Audit.lean) checks the 88-module closure.
  The intersection consequence in the paper uses the separate
  theorem of Feng, Huang and Rao and is not part of that formalization.
- [82](weak-embeddings/) generalizes [80](affine-embeddings/) to
  bounded clustering, with the absence of line segments as the
  precise obstruction criterion. The forward and converse implications
  are proved in Lean, including the reductions from weak separation
  and the open set condition. Its [audit](weak-embeddings/Audit.lean)
  covers 182 modules including [78](additive-growth/) and 80. The
  separate stationary and intersection arguments are paper proofs.
- [84](clock-projections/) proves a finite prediction and return
  estimate in [Lean](clock-projections/Statement.lean), with a common
  cut for all the tested forms. The asymptotic projection and fibre
  bounds are paper proofs. The higher moments use the pairwise
  arithmetic condition (F), not just the absence of exact resonances.

## Tensor and code arguments

- [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf),
  Appendix A, Theorem A.1 concerns **abelian** codes, over any coefficient
  field, for a spectral system on a whole flat. [02](group-codes/) gives
  a separate central descent for nonabelian codes. The
  [flattening rank formula](../formal/NormalCodes/CutRank.lean) itself
  requires neither spectral theory nor commutativity.
  SHA-256 of the reference PDF checked here:
  `532b755b3da3966c6bcca40d8fc0ecbace19c87170c0ee0eb41456185f763a68`.
- [18](catalytic-codes/) uses the abelian formula after a conversion to
  an abelian code. Its separate graph rigidity argument uses the labelled
  nonempty graph, lower degree bound, girth and perfect edge pairings.
  The [Lean rigidity proof](../formal/CatalyticCodes/GraphTensor.lean) and
  [factor closure](../formal/CatalyticCodes/GraphFactorClosure.lean) do not
  depend on the Gaussian cut formula. The
  [unitary conclusion](../formal/CatalyticCodes/UnitaryFactorClosure.lean)
  uses **individual** unit norms of both factors.
  See [20](polar-signs/), [21](four-copies/) and [22](wire-moments/)
  for the role of those hypotheses. The wire-moment LU test has an
  independent Fourier inversion; the catalyst example uses 21.
- In [19](replica-bounds/), as in
  [Wang §III](https://arxiv.org/abs/2612.11944), one reference qubit
  per physical qubit means **2n independent parties**. Joint unitaries
  on the qubit-reference pairs would break the partial-trace argument.
- The [Ivanyos–Qiao decomposition](https://arxiv.org/abs/1708.03495)
  used in [23](dyadic-lift/) is Theorem 18 on ordinary associative
  algebras at fixed characteristic. Its use does not require an
  odd-characteristic involution algorithm. The lift from characteristic
  two to higher powers of two is not an external field theorem.
- [65](spectral-residue/) uses joint convexity from
  [Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf),
  Lemma 2.1, then [18](catalytic-codes/) for ordinary values. Its
  conversion theorem uses the [moment-flow limits](https://arxiv.org/abs/1311.0410v2),
  Theorems 6.4–6.5, and the **published**
  [Hatami–Hatami–Lovett](https://doi.org/10.1016/j.aim.2016.01.019),
  Corollary 3.5, Remark 2.18 and the first dichotomy of Theorem 3.8.
  No marked-form tensor independence criterion is used. The ten-party
  Lean amplitude bound uses neither spectral nor regularity inputs.
- [79](tangent-median/) uses spectral duality, the complete-graph
  bound, the rectangular formula and the three-leg lower bound from
  [Zhou](https://arxiv.org/abs/2611.38525v3), Theorem 2.15, Lemma 3.2,
  Lemma 4.17 and Theorem 5.26. The regular tangent test uses the
  [Euclidean value theorem](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
  and [Alman–Michałek–Vassilevska Williams](https://hexagonmath.org/pdf/2611.01211v1),
  Theorem 3.3 and Lemmas 5.1, 5.2 and 7.2. The barycentric and train
  arguments adapt [Liu](https://hexagonmath.org/pdf/2611.00972v1),
  Sections 4–5. The real-variable Lean estimates start after the
  spectral inputs; the explicit assumptions are visible in the
  [odd bound](tangent-median/Statement.lean).
* [81. Graph menus](graph-menus/): [Zhou](https://arxiv.org/abs/2611.38525v3),
  Theorems 2.15, 3.15 and 3.23, Propositions 2.21 and 3.27,
  Lemmas 2.18, 2.19, 2.31 and 5.24, and Corollary 6.23;
  [Edmonds](https://www.math.u-szeged.hu/~hajnal/courses/MSc_Optimalizalas/Edmonds.pdf)
  for the odd-cut description of perfect matchings. The five independent
  [Lean statements](graph-menus/Statement.lean) cover the radius estimates,
  simplex, uniformity and conditional comparison, not the cited tensor
  inputs or the matching and construction refinements.

## Groups, covers and descent

- [14](matching-tpp/) uses [BDL, Lemma 6.3](https://arxiv.org/abs/1204.1367)
  with twin-free vector lists and factorization rank. Neutral tags do not
  change the dot-product matrix. The passage from a small difference set
  to [GGMT's sumset formulation](https://arxiv.org/abs/2404.02244)
  costs at most a square in the doubling parameter.
- [16](character-profile/) uses [15](price-digits/) for the price bound,
  with additional group representation theory. [17](spectral-flags/)
  uses the two-sided estimate in the primary case, not an unrestricted
  two-sided statement.
- [24](group-compression/) needs the stronger form of
  [Guralnick–Robinson, Theorem 10(ii)](https://infoscience.epfl.ch/server/api/core/bitstreams/314e5ce2-8412-4999-934e-22a854d32066/content)
  involving the commuting probability of the Fitting subgroup. The index
  bound alone would not give the stated exponents.
- [25](cyclic-covers/) gives the discrete covering bound used in
  [26](slice-descent/) for the sharp simple-extension bound. Neither
  the [all-prime counterexample](../formal/SliceDescent/Failure.lean) nor
  the [cubic strength result](../formal/SliceDescent/CubicFailure.lean)
  needs 25 or a descent theorem. The counterexamples in 26 do
  not contradict [Derksen's result](https://arxiv.org/abs/2002.08435v1):
  the original formulation assumes a perfect field. In particular,
  a statement for each fixed field with a field-dependent constant must
  not be confused with a uniform bound.
- [27](bias-compression/) does not import 26, or assume any rank
  comparison for field extensions. Its conditional averaging follows
  [Moshkovitz–Zhu, Lemma 6.2](https://arxiv.org/abs/2603.11038).
  The module pencil bound and the trilinear cyclic expansion are proved
  directly. [Eberhard's Lemma 2.8](https://arxiv.org/abs/2108.01580)
  is used only for an optional individual denominator refinement.
- [28](layer-criterion/) proves the scalar-layer criterion directly.
  The three ring classifications have no dependency on [27](bias-compression/):
  its group lemmas are imported only by a second, explicit three-slot
  construction. The [Chase](https://msp.org/pjm/1962/12-3/pjm-v12-n3-p07-s.pdf)
  argument is proved within the development. The local Gill–Lafon
  classification is used only to identify the middle class by name.
- [29](countable-corner/) uses [28](layer-criterion/) for the
  relation-plane obstruction, general multilinear corner formalism
  and the unrestricted criterion. Cyclic charts, the double-chain
  obstruction and a directed Luzin gap are proved internally; the
  references to Cohen–Kaplansky and Momtahan are for context only.
- [30](quotient-baer/) uses the plane and tensor arguments of
  [28](layer-criterion/) and the regular charts, clopen lemmas and
  directed gap of [29](countable-corner/). The Baer tests are stated
  as multiplier extension on ideals. Klatt–Levy and Momtahan provide
  historical context, not assumed classification theorems.
- [31](layer-packing/) uses the module pencil, zero box and cyclic
  coordinates of [27](bias-compression/) and the three-slot criterion
  of [28](layer-criterion/), all checked internally. It does not use
  the ring classifications of 28–30. The comparison with
  [Eberhard, Corollary 1.3](https://arxiv.org/abs/2108.01580)
  concerns bilinear maps only.
- [32](sliding-pencil/) uses the zero-box bound of
  [27](bias-compression/), the layer conversion of
  [28](layer-criterion/) via [31](layer-packing/), and the
  single-layer, fixed-band and cyclic expansion estimates of 31.
  The new grid theorem and its sharpness are purely about subgroups.
  The interpolation by bisection in 31 is not needed for the new bound.
- [33](mixed-substitution/) uses the simultaneous grid of
  [32](sliding-pencil/), the pencil, large-band estimates and
  cyclic expansion machinery of [31](layer-packing/), and through
  them the module and tensor results of [27](bias-compression/)
  and [28](layer-criterion/). Neither the sharpness examples nor
  the sliding-pencil estimate of 32 are required.
- [34](twin-filtration/) uses the arithmetic layer criterion and the
  corner factorization of [28](layer-criterion/) for the universal theorem.
  The trilinear application also uses compression from [27](bias-compression/)
  and the cyclic conversion of [31](layer-packing/). The Lean proof reuses
  subgroup and numerical lemmas from [31](layer-packing/),
  [32](sliding-pencil/) and [33](mixed-substitution/), not their power
  estimates or the sharpness constructions.
- [35](bias-spectrum/) is independent of the other libraries. Its upper
  bounds and description of the closed spectrum use the prime-field
  partition-rank inverse theorem of
  [Janzer](https://arxiv.org/abs/1902.11207) and
  [Milićević](https://arxiv.org/abs/1902.09830).
  In Lean this is an explicit
  [FieldInverse hypothesis](../formal/BiasSpectrum/Field.lean), not
  an added axiom. The lower bounds and common conductor estimate do
  not depend on it. See 36 for the discharged statements.
- [36](primitive-inverse/) reuses the definitions and basic finite
  Fourier results in [35](bias-spectrum/) to prove the qualitative
  prime-field rank bound [independently](../formal/PrimitiveInverse/Inverse.lean).
  The [root module](../formal/PrimitiveInverse.lean) then applies the
  conditional theorems of 35. The quantitative bounds in the
  literature are not inputs to these proofs.
- [37](local-decoder/) obtains reusable labels from the primary channel
  of [34](twin-filtration/) and the layer criterion of [28](layer-criterion/).
  The lower bounds are independent of both. The fixed partner argument
  uses the cyclic cost and map construction from [31](layer-packing/)
  and [27](bias-compression/), not their upper bounds.
- [38](bias-rigidity/) sharpens the independent replacement and finite
  descent in [35](bias-spectrum/). Its Lean bounds for a fixed value
  depend on the qualitative prime-field inverse theorem proved in
  [36](primitive-inverse/), not a numerical estimate. The manuscript
  algorithms use [Janzer, Theorem 1.10](https://arxiv.org/pdf/1809.10931#page=4)
  for an explicit computable partition-rank bound.
- [39](arity-cost/) uses the separated-digit cost lemma from
  [37](local-decoder/) and the necessary scalar layer test from
  [28](layer-criterion/). The comparison with the upper bound in
  [34](twin-filtration/) is not used in its proof.
- [40](commuting-graphs/) uses the nilpotent case of
  [24](group-compression/) with an elementary normal-core construction.
  No Fitting estimate is needed for the spectrum, rigidity or closure;
  only the sharper quantitative bounds use the Guralnick–Robinson
  inequality. The compact-group interpretation uses the structure
  theorems of [Hofmann–Russo](https://arxiv.org/abs/1001.4856) and
  [Abdollahi–Soleimani Malekan](https://arxiv.org/abs/2103.11336).
- [41](layer-tree/) uses the layer criterion of
  [28](layer-criterion/) and single-depth inspection, arithmetic
  gluing and finite-fragment machinery from [34](twin-filtration/).
  Its upper bounds do not use those of [34](twin-filtration/).
  [37](local-decoder/) and [39](arity-cost/) give lower bounds in
  the respective settings described in the introduction.
- [42](word-spectrum/) uses [35](bias-spectrum/),
  [36](primitive-inverse/) and [38](bias-rigidity/). The group rank
  does not require a free Lie ring comparison. The converse for
  sensors uses Magnus–Witt and integral PBW. The algorithm for fixed
  probabilities additionally uses the effective bound of [38](bias-rigidity/).
- [43](block-descent/) uses the cyclic dual size bound of
  [27](bias-compression/) and the finite-label criterion of
  [28](layer-criterion/). The Hall and image-size theorems use no
  external rank theorem. The optional threshold estimate in §6
  uses [Iwamasa, Theorem 1.1](https://arxiv.org/abs/2611.31963v2);
  §6 is not part of the Lean claims or needed for the main results.
- [44](polynomial-spectrum/) proves marked inversion and exact
  realization independently. Its multilinear lower bounds use
  [35](bias-spectrum/) with the inverse theorem discharged by
  [36](primitive-inverse/). No Gowers inverse theorem is assumed.
  The effective estimates, finite-ring and ordinary-field versions,
  and separate linear blocks for joint and Boolean spectra are
  manuscript arguments; see §7 for the precise formal scope.
- [45](priced-cover/) uses elementary arithmetic from
  [37](local-decoder/). Its fixed-exponent bound is independent
  of the mixed-input obstruction of [39](arity-cost/) and the
  block theorem of [43](block-descent/); the latter is used for
  comparison in the bilinear application.
- [46](nilpotent-systems/) transfers the equation probabilities of
  [44](polynomial-spectrum/) to nilpotent group actions. The incidence
  and fixed-point equalities for single tests do not use a coding
  classification. The manuscript uses the minimum-weight theorem
  of Delsarte, Goethals and MacWilliams for prime rigidity, and
  Kasami–Tokura for the scalar binary step of the small-motion list.
- [67](marked-complexity/) gives three independent-of-regularity
  counterexamples to [Manners](https://arxiv.org/abs/2109.05731v1),
  Conjectures 1.1.7, 7.2.1 and 7.4.1, not to the symmetric theorem.
  The counterexample in §2 also precludes the marked test in the
  [Hatami–Hatami–Lovett preprint](https://arxiv.org/abs/1403.7703v2),
  Theorem 3.14. The [published paper](https://doi.org/10.1016/j.aim.2016.01.019),
  Theorem 3.17, assumes joint independence. Our qualitative ring
  criterion uses its Corollary 3.5, Remark 2.18, Lemma 3.14 and the
  first dichotomy of Theorem 3.8, not Theorem 3.17.
- [69](eliminate/) separates the proof rules of
  [Manners](https://arxiv.org/abs/2109.05731v1), Conjecture 7.3.2.
  The binary separation does not use the analytic implications or
  regularity. Its Lean syntax extends [67](marked-complexity/).
  The marked cube interpretation of the integer test uses the
  qualitative criterion of 67; the complexity statement reduces
  [graph three-colourability](https://doi.org/10.1016/0304-3975(76)90059-1).

## Convexity, tolerance and set systems

- [48](valued-hulls/) works over valuation rings. The partition,
  colourful and selection proofs need no general-position hypothesis.
  The colour-profile result in §6 is a manuscript argument under
  breadth, not an invocation of the corresponding Leray bound.
- [50](tolerance-trees/) and [54](tolerance-pairs/) prove collapse
  bounds directly. The latter imports interval-removal definitions
  and lemmas from the former. [52](leray-colours/) instead works
  over a field from augmented cochains; its main proof includes
  the union bound. The two applications in §5 use external results
  on Stanley–Reisner rings and topological colourful Helly.
- [56](tolerance-clocks/) uses the collapse language of
  [50](tolerance-trees/) and proves the existence of an interval
  presentation for convex nerves. No such presentation is assumed
  for arbitrary collapsible input. [58](extreme-balls/) uses the
  same critical-family parameter and constructs Euclidean examples.
- [60](exact-tuza/) proves the exact short-side extremum by a
  finite argument, independently of the asymptotic estimates in
  the literature. Its geometric consequences use [56](tolerance-clocks/)
  and [58](extreme-balls/). The LP-type interpretation and passage
  from collapsibility to a Leray bound are manuscript arguments.
- [83](steiner-matching/) proves the Euclidean bound, the equality
  classification and distinct-point sharpness in Lean. It constructs
  the matching certificate using Tutte's theorem, without assuming
  the matching-polytope theorem, and checks the rational intervals
  by kernel reduction. Its [audit](steiner-matching/Audit.lean)
  covers 56 local modules, independent of [81](graph-menus/).
- [85](star-ratio/) proves the sharp star Steiner ratio in dimensions
  at least three as a spherical mean, its value in three dimensions,
  and the explicit finite weighted bound. Its
  [audit](star-ratio/Audit.lean) covers 21 local modules independent
  of [83](steiner-matching/). Spherical designs for sharp deficit
  order, the gamma formula and the planar estimate are paper proofs.
- [87](planar-star/) proves the sharp planar ratio, its explicit
  weighted deficit and the exact polygon sums. It imports
  [85](star-ratio/) for the combined all-dimensions result.
  Its [audit](planar-star/Audit.lean) covers 78 local modules. The
  determinant is checked by kernel reduction. The asymptotic expansion
  of the polygon ratio is a paper calculation.
- [89](polygon-star/) proves the exact fixed-cardinality planar result
  for equal masses and its equality case. It reuses the radial inequality
  and circle kernels of [87](planar-star/), adding a signed chord theorem
  and a stronger contact inequality. The [audit](polygon-star/Audit.lean)
  covers 121 local modules, including the packed polynomial checks.
  The coefficient counts and asymptotic expansion are not proof inputs.
- [91](vertex-pairs/) gives three distinct-point counterexamples for
  site stars versus maximum matchings. The first two use diameter and
  the last uses vertex prices. The [audit](vertex-pairs/Audit.lean)
  covers 11 local modules, independent of [83](steiner-matching/).
  The asymptotic proportions calculation is not a proof input.
