<!-- 93 convex -->
# Six gaps and infinitely many sign changes on the Reuleaux triangle

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean entry](../../formal/ReuleauxGaps.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

The probability maximizing mean distance on the Reuleaux triangle
has an atom at each corner and leaves six equal open gaps. Across
each free end of a gap its density jumps from zero to a positive
value. Allowing signed measures of mass one increases the optimum by
about **$6.09\times10^{-18}$**. This strict inequality is proved
without estimating either optimum numerically.

The signed maximizer exists. Its density changes sign infinitely
often near every vertex. Successive zeros are asymptotically a factor
of about 4558 closer to the corner: the leading term is
$\mathrm{Re}(C s^\gamma)$ with $C\ne0$ and
$\gamma\simeq 0.434581+0.372901i$. Here $s$ denotes arc length
from that vertex.

This addresses the charge, gap and energy questions in
[Finch, §7](https://arxiv.org/abs/2612.01755).
The shape optimization and the rendezvous number are separate problems.

## Verification

- [Obstruction](../../formal/ReuleauxGaps/Obstruction.lean) proves
  directly that a continuous solution of the stated half-arc integral
  equation cannot be nonnegative. It only needs the equation on a short
  strip. The proof uses the explicit chord formulas and a logarithmic
  derivative version of the Hardy obstruction.
- [Oscillation](../../formal/ReuleauxGaps/Forced.lean) proves both
  signs occur arbitrarily close to the vertex, **assuming** the bounds
  on $P$ and $A$ displayed in the [standalone statement](Statement.lean).
  No corner limit or decay rate is assumed. The input bounds come from
  the Taylor argument in §6 and [corner.py](corner.py), a separate
  integer interval check on 514 boxes.
- [cuts.py](cuts.py) supplies the integer checks for the numerical
  appendix, including the cut residuals. Its analytic error bounds
  are in the paper. The energy reduction and existence arguments,
  classification of the gaps, asymptotic expansion and Mellin analysis
  are **not** formalized in Lean.

From the repository root in the pinned Lean environment:

~~~sh
lake build ReuleauxGaps
lake env lean -t0 -DwarningAsError=true papers/reuleaux-gaps/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/reuleaux-gaps/Audit.lean
lake env leanchecker --fresh -v ReuleauxGaps
python3 papers/reuleaux-gaps/corner.py
python3 papers/reuleaux-gaps/cuts.py
~~~

The scripts require only the Python standard library. Use a normal
interpreter with assertions enabled. The larger run includes a dense
2400-node quadrature check. Floating point is used to seed the search
for nodes, not to certify them.
