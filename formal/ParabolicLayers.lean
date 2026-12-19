import ParabolicLayers.Witness
import ParabolicLayers.Rigidity
import ParabolicLayers.AlgebraicCurves

/-!
A dimension drop in the triangular case with a preserved parabolic foliation.

* `ParabolicLayers.witness` verifies the contracting maps, separation, exponents,
  absence of a single supporting quadratic, the projection and actual dimension.
* `ParabolicLayers.algebraic_curve_null` proves every real algebraic curve has zero mass.
* `ParabolicLayers.rigidity` classifies all nonvertical projectively covariant
  affine fields. `ParabolicLayers.straighten` gives the change of coordinates.

No irreducible-system assertion is involved.
-/
