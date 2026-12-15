<!-- 97 convex -->
# A slit that increases the rendezvous value

[All papers](../README.md) · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/SlitRendezvous.lean) · [Statement](Statement.lean) · [Audit](Audit.lean)

Start with the boundary of the Reuleaux triangle of width one.
On any arc from either endpoint, delete just the open segment of arc
between angular distances 0 and 0.00001. Keep both ends of the cut.
The remaining curve is compact and connected and still has diameter
one. **Its rendezvous value is strictly larger.**

The same holds for arbitrarily short cuts. Any open subinterval of the
one above works if it contains a particular point between $10^{-10}$ and
$5\cdot10^{-9}$ from the corner, measured along the arc.

This disproves the longstanding proposal for the planar maximum.
The maximum itself is still open. Compare the separate results on
[expected distance](../plane-diameter/) and [charge on the boundary](../reuleaux-gaps/).
The energy maximizer is not the minimizing player of the distance game.

## What is checked

* The paper constructs two different laws whose potentials give
  complementary bounds, using two simultaneous scalar equations.
  [ren.py](ren.py) checks the two fixed-end tables with integers and
  rational comparisons using [cuts.py](../reuleaux-gaps/cuts.py).
  The passage from quadrature to continuous kernels, strip estimates,
  existence of the parameters and the analytic identities are paper arguments.
* Lean checks the strict contact signs from the two moments, the four
  face signs with outward input bounds, minimization over probabilities
  on an arbitrary closed subset of a compact metric space, and the
  six-charge contraction **without** a symmetry assumption on a rival.
  In particular this is not just a comparison of symmetric competitors.
* The [entry statement](Statement.lean) is conditional, not an
  end-to-end Lean proof about a concrete planar curve.
  [ArcPair](../../formal/SlitRendezvous/Bridge.lean) supplies the two
  moment systems and the back-substitution identities.
  [Respond](../../formal/SlitRendezvous/Slit.lean) supplies the
  [signed column equations and bounds](../../formal/SlitRendezvous/Recovery.lean)
  obtained by applying the differential operator to a tied rival.
  Lean deduces strict increase of the minimizing value. The identification
  with Gross's number, realization of the analytic inputs and the
  upper bound for all continua are in the manuscript.

Run from the repository root:

```sh
python3 -B papers/slit-rendezvous/ren.py
lake build SlitRendezvous
lake env lean -t0 -DwarningAsError=true papers/slit-rendezvous/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/slit-rendezvous/Audit.lean
lake env leanchecker --fresh -v SlitRendezvous
```
