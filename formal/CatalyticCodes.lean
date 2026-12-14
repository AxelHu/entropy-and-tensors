import CatalyticCodes.Gram
import CatalyticCodes.Slices
import CatalyticCodes.Invariant
import CatalyticCodes.Toggle
import CatalyticCodes.Signs
import CatalyticCodes.Holonomy
import CatalyticCodes.ClosedStar
import CatalyticCodes.MonomialAxis
import CatalyticCodes.SiteFactor
import CatalyticCodes.GraphTensor
import CatalyticCodes.GraphFactors
import CatalyticCodes.JointAxes
import CatalyticCodes.FactorWeights
import CatalyticCodes.GraphFactorClosure
import CatalyticCodes.UnitaryFactorClosure

/-!
Catalytic CSS reduction and the signs of graph tensors.

* Quaternion, Exchange, Gram: nine-register equivalence, naturality,
  phase correction and the evaluation-pairing identity.
* Fourier: extension, code cardinality and the hyperbolic Fourier transform.
* Invariant, Toggle: flag identity, price and moment dichotomy,
  four-replica sign-reversing certificate for the qubit pentagon.
* Slices, OddWalk, Factors: cut-space isolation and recovery of the
  diagonal algebra, odd-walk rigidity and orthogonality of tensor factors.
* Signs: the preferred-representative equations force a polarization.
* Holonomy: encoding arbitrary systems of linear operators by invertibles.
* ClosedStar and MonomialAxis: private exterior neighbours, slice ranges
  and intrinsic axes, normalization of diagonal algebras and the
  recovery of a pairing from centered edge identities.
* TensorCovariance, BoxIntersection, RestrictionTensor, SiteFactor:
  covariance under invertible basis changes and the grouped-product
  law for the full local preserving algebra.
* GraphCoefficients, GraphCovariance, GraphIsometry, GraphRigidity,
  GraphWeights, GraphTensor: end-to-end local invertible rigidity of the
  normalized tensor product, including all scalar and local Pauli gauges.
* GraphFactorClosure: arbitrary pure factors under local invertibles are
  graph states of the two recovered perfect orthogonal summands. Its proof
  includes the actual grouped cut, product eigenbases and local weights.
* UnitaryAxes, UnitaryChanges, UnitaryRecovery, UnitaryFactorClosure:
  the unitary refinement for normalized factors, from orthonormal product
  eigenbases to unit-modulus weights and the exact factor identifications.

The accompanying paper also treats catalytic equivalence, positivity,
and arithmetic classification.
-/
