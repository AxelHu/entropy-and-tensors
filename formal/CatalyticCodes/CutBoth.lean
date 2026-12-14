import CatalyticCodes.CutSupport
import CatalyticCodes.CutBasis

/-! # Separating the two actions on products of coordinate spaces -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open TensorCovariance SiteFactor BoxIntersection TensorProduct
noncomputable section
variable {X Y R R' : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
  [AddCommGroup R'] [Module ℂ R'] [FiniteDimensional ℂ R']

theorem restrict_both (S : Submodule ℂ ((X → ℂ) ⊗[ℂ] R))
    (T : Submodule ℂ ((Y → ℂ) ⊗[ℂ] R'))
    (h : Function.Injective (restrictSite ((Box S T).map grouping.toLinearMap))) :
    Function.Injective (restrictSite S) ∧ Function.Injective (restrictSite T) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [injective_iff_map_eq_zero,injective_iff_map_eq_zero]
  constructor
  · intro A hA
    have e := kill_tensors S T h (A ⊗ₜ[ℂ] (LinearMap.id : Module.End ℂ (Y → ℂ))) (by
      rw [map_tmul,hA,zero_tmul])
    ext f i
    have t := congrFun (congrArg (binary X Y) (LinearMap.congr_fun e (f ⊗ₜ[ℂ] (1 : Y → ℂ)))) (i,y)
    simpa [operatorGrouping,homTensorHomEquiv_apply,homTensorHomMap_apply,binary_tmul] using t
  · intro A hA
    have e := kill_tensors S T h ((LinearMap.id : Module.End ℂ (X → ℂ)) ⊗ₜ[ℂ] A) (by
      rw [map_tmul,hA,tmul_zero])
    ext f i
    have t := congrFun (congrArg (binary X Y) (LinearMap.congr_fun e ((1 : X → ℂ) ⊗ₜ[ℂ] f))) (x,i)
    simpa [operatorGrouping,homTensorHomEquiv_apply,homTensorHomMap_apply,binary_tmul] using t

end
end CatalyticCodes.FactorCut
