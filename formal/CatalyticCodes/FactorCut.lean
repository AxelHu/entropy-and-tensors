import CatalyticCodes.CutFaithful
import CatalyticCodes.CutBoth
import CatalyticCodes.CutConjugate
import CatalyticCodes.CutRange

/-! # Recovery of the one-neighbour operators of both factors -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}
variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
  [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]


theorem faithful_split (U : Words X → ℂ) (W : Words Y → ℂ)
    [Nonempty (X j.val)] [Nonempty (Y j.val)]
    (h : Faithful G i j (group U W)) :
    Faithful G i j U ∧ Faithful G i j W := by
  rw [faithful_iff,grouped_range] at h
  rw [faithful_iff,faithful_iff]
  exact restrict_both _ _ (descend_along _ _ _ h)

theorem grouped_mem_iff (U : Words X → ℂ) (W : Words Y → ℂ)
    (hU : Faithful G i j U) (hW : Faithful G i j W)
    (D : Module.End ℂ ((X j.val × Y j.val) → ℂ)) :
    D ∈ sitePreservers G i j (group U W) ↔
      ∃ z ∈ Box (sitePreservers G i j U) (sitePreservers G i j W),
        ∀ t, D (binary _ _ t) = binary _ _ (operatorGrouping z t) := by
  unfold sitePreservers
  rw [grouped_range]
  exact grouped_transport _ _ ((faithful_iff _ _ _ _).mp hU)
    ((faithful_iff _ _ _ _).mp hW) _ _ D

end
end CatalyticCodes.FactorCut

#print axioms CatalyticCodes.FactorCut.faithful_split
#print axioms CatalyticCodes.FactorCut.grouped_mem_iff
