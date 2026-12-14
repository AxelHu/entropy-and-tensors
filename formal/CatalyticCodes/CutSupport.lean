import CatalyticCodes.SiteFactor

/-! # Faithfulness descends from a grouped slice to both factors -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open TensorCovariance SiteFactor BoxIntersection TensorProduct
noncomputable section

variable {K V R V' R' P Q : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup R] [Module K R]
  [AddCommGroup V'] [Module K V'] [AddCommGroup R'] [Module K R']
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

theorem descend_along (S : Submodule K (V ⊗[K] R)) (e : V ≃ₗ[K] P) (r : R ≃ₗ[K] Q)
    (h : Function.Injective (restrictSite (S.map (TensorProduct.congr e r).toLinearMap))) :
    Function.Injective (restrictSite S) := by
  intro A B hAB
  have he : conjugate e A = conjugate e B := by
    apply h
    apply LinearMap.ext
    rintro ⟨_,⟨x,hx,rfl⟩⟩
    have eq : act R A x = act R B x := LinearMap.congr_fun hAB ⟨x,hx⟩
    exact (LinearMap.congr_fun (act_naturality e r A) x).symm.trans
      ((congrArg (TensorProduct.congr e r) eq).trans
        (LinearMap.congr_fun (act_naturality e r B) x))
  ext x
  simpa [conjugate] using LinearMap.congr_fun he (e x)

variable [FiniteDimensional K V] [FiniteDimensional K R]
  [FiniteDimensional K V'] [FiniteDimensional K R']

theorem kill_tensors (S : Submodule K (V ⊗[K] R)) (T : Submodule K (V' ⊗[K] R'))
    (h : Function.Injective (restrictSite ((Box S T).map grouping.toLinearMap)))
    (z : (V →ₗ[K] V) ⊗[K] (V' →ₗ[K] V'))
    (hz : TensorProduct.map (restrictSite S) (restrictSite T) z = 0) :
    operatorGrouping z = 0 := by
  apply h
  rw [map_zero]
  apply LinearMap.ext
  rintro ⟨_,⟨_,⟨y,rfl⟩,rfl⟩⟩
  change act _ (operatorGrouping z) (grouping (TensorProduct.mapIncl S T y)) = 0
  rw [← regroup_action S T,hz,map_zero,LinearMap.zero_apply,map_zero]

end
end CatalyticCodes.FactorCut
