import CatalyticCodes.SiteFactor

/-! # Transport of the two preserving algebras -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open TensorCovariance SiteFactor BoxIntersection TensorProduct
noncomputable section

variable {K V R V' R' P Q : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup R] [Module K R]
  [AddCommGroup V'] [Module K V'] [AddCommGroup R'] [Module K R']
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

variable [FiniteDimensional K V] [FiniteDimensional K R]
  [FiniteDimensional K V'] [FiniteDimensional K R']

theorem grouped_transport (S : Submodule K (V ⊗[K] R)) (T : Submodule K (V' ⊗[K] R'))
    (hS : Function.Injective (restrictSite S)) (hT : Function.Injective (restrictSite T))
    (e : (V ⊗[K] V') ≃ₗ[K] P) (r : (R ⊗[K] R') ≃ₗ[K] Q) (D : P →ₗ[K] P) :
    D ∈ preservers (((Box S T).map grouping.toLinearMap).map (TensorProduct.congr e r).toLinearMap) ↔
    ∃ z ∈ Box (preservers S) (preservers T), ∀ t, D (e t) = e (operatorGrouping z t) := by
  rw [mem_preservers]
  let E := ((Box S T).map grouping.toLinearMap)
  have h (z : (V →ₗ[K] V) ⊗[K] (V' →ₗ[K] V')) (hz : ∀ t, D (e t) = e (operatorGrouping z t)) :
      preserves (E.map (TensorProduct.congr e r).toLinearMap) D ↔
      z ∈ Box (preservers S) (preservers T) := by
    have eq : D = conjugate e (operatorGrouping z) := by
      apply LinearMap.ext
      intro p
      obtain ⟨t,rfl⟩ := e.surjective p
      simpa [conjugate] using hz t
    rw [eq,preserves_transport]
    exact grouped_preservers_of_injective S T hS hT z
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := (homTensorHomEquiv K V V' V V').surjective (conjugate e.symm D)
    have hz' : ∀ t, D (e t) = e (operatorGrouping z t) := by
      change operatorGrouping z = conjugate e.symm D at hz
      intro t
      simp [hz,conjugate]
    exact ⟨z,(h z hz').mp hp,hz'⟩
  · rintro ⟨z,hm,hz⟩
    exact (h z hz).mpr hm

end
end CatalyticCodes.FactorCut
