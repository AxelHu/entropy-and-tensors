import CatalyticCodes.RestrictionTensor
import CatalyticCodes.TensorCovariance

/-! # Preservation on a grouped product of slices

After regrouping one site's factors, its full slice-preserving operator
space identifies with the tensor product of those of the two original
slices, provided that both original slices have full one-site support.
-/

open scoped TensorProduct
namespace CatalyticCodes.SiteFactor

open BoxIntersection RestrictionTensor TensorCovariance TensorProduct
variable {K V R V' R' : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup R] [Module K R]
variable [AddCommGroup V'] [Module K V'] [AddCommGroup R'] [Module K R']
variable [FiniteDimensional K V] [FiniteDimensional K R]
  [FiniteDimensional K V'] [FiniteDimensional K R']

abbrev grouping := tensorTensorTensorComm K V R V' R'

noncomputable abbrev operatorGrouping := homTensorHomEquiv K V V' V V'

abbrev preservers (S : Submodule K (V ⊗[K] R)) : Submodule K (V →ₗ[K] V) :=
  (through S).range.comap (restrictSite S)

omit [FiniteDimensional K V] [FiniteDimensional K R] in
theorem mem_preservers (S : Submodule K (V ⊗[K] R)) (A : V →ₗ[K] V) :
    A ∈ preservers S ↔ preserves S A := by
  change restrictSite S A ∈ (through S).range ↔ _
  rw [through_mem]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.val x.property⟩

theorem regroup_action (S : Submodule K (V ⊗[K] R)) (T : Submodule K (V' ⊗[K] R'))
    (z : (V →ₗ[K] V) ⊗[K] (V' →ₗ[K] V')) (y : S ⊗[K] T) :
    grouping (K := K) (V := V) (R := R) (V' := V') (R' := R')
      (homTensorHomEquiv K S T (V ⊗[K] R) (V' ⊗[K] R')
        (TensorProduct.map (restrictSite S) (restrictSite T) z) y) =
    act (R ⊗[K] R') (operatorGrouping z) (grouping (TensorProduct.mapIncl S T y)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [act]
  | tmul a b =>
    have ht := TensorProduct.tensorTensorTensorComm_comp_map K
      a (LinearMap.id : R →ₗ[K] R) b (LinearMap.id : R' →ₗ[K] R')
    simp only [TensorProduct.map_tmul, homTensorHomEquiv_apply, homTensorHomMap_apply]
    change _ = act (R ⊗[K] R') (TensorProduct.map a b) (grouping (TensorProduct.mapIncl S T y))
    have hrestr : TensorProduct.map (restrictSite S a) (restrictSite T b) y =
        TensorProduct.map (a.rTensor R) (b.rTensor R') (TensorProduct.mapIncl S T y) := by
      simp [restrictSite, TensorProduct.map_map]
    rw [hrestr]
    simpa only [act, LinearMap.rTensor, TensorProduct.map_id, LinearMap.comp_apply,
      LinearEquiv.coe_coe] using LinearMap.congr_fun ht (TensorProduct.mapIncl S T y)
  | add z₁ z₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, act, TensorProduct.map_add_left] at *
    exact congrArg₂ (· + ·) h₁ h₂

/-- The grouped two-factor slice-preserving operator algebra, pulled back
along the standard Hom tensor equivalence, is the rectangular tensor
subspace of the two local preserving algebras. No unitary structure is
used, and the operator in the grouped site need not be a simple tensor. -/
theorem grouped_preservers_of_injective
    (S : Submodule K (V ⊗[K] R)) (T : Submodule K (V' ⊗[K] R'))
    (hS : Function.Injective (restrictSite S)) (hT : Function.Injective (restrictSite T))
    (z : (V →ₗ[K] V) ⊗[K] (V' →ₗ[K] V')) :
    preserves ((Box S T).map
      (grouping (K := K) (V := V) (R := R) (V' := V') (R' := R')).toLinearMap)
      (operatorGrouping z) ↔
        z ∈ Box (preservers S) (preservers T) := by
  rw [← actual_preserving_tensor S T (restrictSite S) (restrictSite T)
    hS hT]
  let e := grouping (K := K) (V := V) (R := R) (V' := V') (R' := R')
  constructor
  · intro h y
    have hx : e (TensorProduct.mapIncl S T y) ∈ (Box S T).map e.toLinearMap :=
      Submodule.mem_map.mpr ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨w, hw, he⟩ := Submodule.mem_map.mp (h _ hx)
    have hw' := e.injective (he.trans (regroup_action S T z y).symm)
    exact hw' ▸ hw
  · rintro h _ ⟨_,⟨y,rfl⟩,rfl⟩
    exact Submodule.mem_map.mpr ⟨_, h y, regroup_action S T z y⟩

theorem grouped_preservers
    (S : Submodule K (V ⊗[K] R)) (T : Submodule K (V' ⊗[K] R'))
    (hS : localSupport S = ⊤) (hT : localSupport T = ⊤)
    (z : (V →ₗ[K] V) ⊗[K] (V' →ₗ[K] V')) :
    preserves ((Box S T).map
      (grouping (K := K) (V := V) (R := R) (V' := V') (R' := R')).toLinearMap)
      (operatorGrouping z) ↔
        z ∈ Box (preservers S) (preservers T) :=
  grouped_preservers_of_injective S T (restrictSite_injective S hS)
    (restrictSite_injective T hT) z

end CatalyticCodes.SiteFactor

#print axioms CatalyticCodes.SiteFactor.grouped_preservers
