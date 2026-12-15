import SpectralResidue.Detection
import SpectralResidue.Reduction
import SpectralResidue.Generic
import SpectralResidue.Distance
import SpectralResidue.Catalyst

/-!
Spectral reduction and catalysis.

* Ray, Generic, Detection, Reduction: profile limits, finite-scale detection
  and equal residues from the fold estimate. Inputs are ray convexity and
  scalar price inequalities; we do not formalize arithmetic spectral theory.
* Average, Cross, Translate, Axes, Kernel: a fourth-power estimate for
  finite orthogonal phases on translates of the glued pair space.
* FiveShift, FivePhase: the explicit two pairings over the field of five
  elements and the resulting bound for all block lengths and all tests.
* Dual, FiveAmp, Distance: arbitrary doubled column contractions, including
  the full ten-party overlap with support given by the evaluation code;
  injectivity and the absence of disjoint nonzero words.
* Catalyst: the overlap bound with arbitrary auxiliary coefficients.

The general code classification and its external analytic inputs are
manuscript arguments. No inference from the special case to that
classification is used here.
-/
