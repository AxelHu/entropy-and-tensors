<!-- 95 convex -->
# The largest mean distance in the plane

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/PlaneDiameter.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Two points are drawn independently from the **same** probability
distribution. Both the distribution and its supporting planar set of
diameter one are up to us. The Reuleaux triangle attains the largest
possible expected distance. It is the unique maximizing convex body of
constant width one, up to congruence.

This proves [Finch's shape conjecture, 1.3](https://arxiv.org/abs/2612.01755).
There is a quantitative loss. If $r$ is the minimum enclosing radius,
the maximum expectation is at least
$(\pi-6\arccos(1/(2r)))/6000$ below the optimum, hence at least
$0.003(1/\sqrt3-r)$ below it. This does not require knowing the
maximizing charge, studied [separately](../reuleaux-gaps/README.md).
A constant-width body within $\varepsilon$ of optimal has Hausdorff
distance at most $6000\varepsilon$ from a copy of the triangle.

Three contacts with the minimum enclosing circle constrain the shape.
We enlarge the competitors, even allowing diameter greater than one.
Interpolating the *positions* of boundary points, rather than their
energies, controls the loss quadratically. A square-spaced mesh reaches
all the way to the limiting shape, without a punctured neighbourhood
left over.

## Verification

The lower reference comparison is now proved in Lean. For the upper side, the executable integer grid and row checker have a Lean proof of soundness for the exact real-labelled panels, and 292 of the 292 comparisons are kernel checked: [the exact comparison at n=25](UpperSample.lean) and [the other integer certificates](upper-cases/). The reduction from a general mesh point to one of exactly 292 sorted triples is now formalized: rotating or reflecting all the real marks carries both the panel subdivision and the upper bound. All 292 original comparisons now import into the single replayed endpoint. The six final declarations are kernel checked and do not assume an accepted numerical table.

* The [statement](Statement.lean) uses Euclidean distance and the
  supremum over Borel probability measures. The example body's
  compactness, convexity, width and diameter are unconditional.
  The statements in that file expose the upper-table input used by each
  modular proof. The generated `FinchVerified.Main` module discharges it
  via the complete exact case enumeration, and proves maximality,
  the circumradius and Hausdorff estimates, and constant-width
  uniqueness without a numerical hypothesis. The lower portion is
  supplied by [the conic certificate](../../formal/PlaneDiameter/ConicLower.lean).
  Lean proves the geometric reduction, interpolations, measure
  approximation, signed quadratic upper bound and error propagation.
  It reuses the negative-type proof from [Steiner matching](../steiner-matching/).
* The lower witness has 216 points on the **exact** three circular arcs. In coordinates `z=x/√3+iy`, both 120° rotation and squared distance are rational. Seventy-two integer charge values, one two-unit mass correction, and kernel reduction verify the complete 216 × 216 lower distance matrix and weighted sum. No Python, NumPy, trusted native decision tactic or trigonometric rounding is needed for this part. It certifies a value at least 0.667527611795835…, above the target 0.6675276 even after the error allowance.
* [Table.lean](../../formal/PlaneDiameter/Table.lean) spells out the
  integer charges, matrix accuracy and row tests required. Run
  [diameter.py](diameter.py) with NumPy installed. The floating-point
  solve only proposes charges. Acceptance of the lower bound and
  all 292 upper bounds (up to symmetry) uses integers and rational
  comparisons, with strict slack greater than $10^{-7}$.
  [UpperAssembly](../../formal/PlaneDiameter/UpperAssembly.lean) now
  proves the Taylor and rounding enclosures, the endpoint identifications
  (including collapsed arcs), and the implication from a successful
  integer check to the actual upper bound. [UpperStatement](UpperStatement.lean)
  checks that integer acceptance of the 292 enumerated cases gives the
  full `Tables` hypothesis already used by the main proof. All 292
  candidates passed a separate exact integer **runtime diagnostic**;
  this separate diagnostic is not the kernel acceptance check reported above. The optional
  `certify_upper` tactic generates literal distances as proposals and
  has the kernel check both the rounded grid and the square-root
  inequalities; it does not use `native_decide`.
* [Compact law attainment](../../formal/PlaneDiameter/CompactLaw.lean)
  checks that the energy is attained on every nonempty compact set.
  Given the finite upper table, equality holds exactly when some rigid
  alignment lies inside the Reuleaux triangle and contains the support
  of a maximizing probability on that triangle. The separate
  [unique-law proof](../../formal/PlaneDiameter/UniqueLaw.lean) shows
  that the maximizing law is unique on any nonempty compact set.
  The signed energy comparison is an average of squares of
  one-dimensional distribution differences, and Fourier uniqueness
  identifies the law in the zero case. The equality description now
  names the unique maximizing charge of the reference triangle.
  The [Hausdorff estimate](../../formal/PlaneDiameter/Hausdorff.lean) is proved from the table separately: each arc is traced with speed at most one in the gap parameter; constant width and convexity give the reverse inclusion at the same distance. The resulting stability constant is 6000.

Run from the repository root:

```sh
OPENBLAS_NUM_THREADS=1 python3 papers/plane-diameter/diameter.py
lake build PlaneDiameter +PlaneDiameter.CompactLaw +PlaneDiameter.Hausdorff +PlaneDiameter.UniqueLaw +PlaneDiameter.UpperKernelTactic
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/UpperSample.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/UpperStatement.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/Audit.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/CompactLawAudit.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/HausdorffAudit.lean
lake env lean -t0 -DwarningAsError=true papers/plane-diameter/UniqueLawAudit.lean
lake env leanchecker --fresh -v PlaneDiameter
```

To rerun the exact integer diagnostic independently of the kernel proof:

```sh
OPENBLAS_NUM_THREADS=1 python3 papers/plane-diameter/propose_upper.py > /tmp/finch-upper.jsonl
lake env lean --run papers/plane-diameter/UpperDiagnostic.lean /tmp/finch-upper.jsonl
```

The completed dense comparisons are replayable via the [sharded exact certificate](dense-cases/README.md); [completed dense cases](dense-cases/VERIFIED.md). The checked endpoint is the same original Boolean comparison.


The [full-table proof organizer](assemble-checks.py) generates a Lean
check of equality between the literal coverage list and the original
292 sorted rows. The coverage check already passes in the kernel. To
complete a fresh replay of the endpoint, compile the dense and ordinary
row certificates before asking Lean to assemble their proofs:

```sh
lake build PlaneDiameter +PlaneDiameter.CompactLaw +PlaneDiameter.Hausdorff +PlaneDiameter.UniqueLaw +PlaneDiameter.UpperKernelTactic
bash papers/plane-diameter/dense-cases/run-all.sh
bash papers/plane-diameter/replay-endpoint.sh compile-ordinary
bash papers/plane-diameter/replay-endpoint.sh final
```

The organizer provides no trusted proof assumptions. A missing certificate
causes the final build to fail. The aggregate `FinchVerified.complete`
has no axioms, and `FinchVerified.tables` and the six endpoint declarations
use only standard foundational Lean axioms. The endpoint includes the
support criterion in terms of the unique maximizing reference law, not an
explicit formula for the maximizing charge. These are substantial replays;
use a fresh output directory for cold builds.
