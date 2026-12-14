import CatalyticCodes.BoxIntersection
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Tensoring slice-preserving operator spaces

For injective restrictions into spaces of linear actions on two slices,
the actual preservers of their tensor-product slice are precisely the
tensor product of the two preserving spaces. The injectivity hypothesis
is the full one-site support used in the pairing-tensor manuscript.
-/

open scoped TensorProduct
open TensorProduct
namespace CatalyticCodes.RestrictionTensor

variable {K M N W X : Type*} [Field K]
variable [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
variable [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

open CatalyticCodes.BoxIntersection

abbrev through (S : Submodule K W) : (S →ₗ[K] S) →ₗ[K] (S →ₗ[K] W) :=
  LinearMap.compRight K S.subtype

theorem through_mem (S : Submodule K W) (f : S →ₗ[K] W) :
    f ∈ (through S).range ↔ ∀ x : S, f x ∈ S := by
  constructor
  · rintro ⟨g, rfl⟩ x
    exact (g x).property
  · intro h
    exact ⟨f.codRestrict S h, rfl⟩

section Finite

variable [FiniteDimensional K W] [FiniteDimensional K X]

private theorem hom_through (S : Submodule K W) (T : Submodule K X)
    (u : (S →ₗ[K] S) ⊗[K] (T →ₗ[K] T)) :
    homTensorHomEquiv K S T W X (TensorProduct.map (through S) (through T) u) =
      (TensorProduct.mapIncl S T).comp (homTensorHomEquiv K S T S T u) := by
  have hl : (homTensorHomEquiv K S T W X).toLinearMap.comp
        (TensorProduct.map (through S) (through T)) =
      (LinearMap.compRight K (TensorProduct.mapIncl S T)).comp
        (homTensorHomEquiv K S T S T).toLinearMap := by
    apply TensorProduct.ext'
    intro a b
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      homTensorHomEquiv_apply, homTensorHomMap_apply, LinearMap.compRight_apply]
    rfl
  exact LinearMap.congr_fun hl u

/-- Membership in the tensor product of the through-subspaces is exactly
the condition on the represented linear map, tested on every vector of the
product source slice. -/
theorem actual_target (S : Submodule K W) (T : Submodule K X)
    (z : (S →ₗ[K] W) ⊗[K] (T →ₗ[K] X)) :
    z ∈ Box (through S).range (through T).range ↔
      ∀ y : S ⊗[K] T, homTensorHomEquiv K S T W X z y ∈ Box S T := by
  have hr : Box (through S).range (through T).range =
      LinearMap.range (TensorProduct.map (through S) (through T)) := by
    change LinearMap.range (TensorProduct.mapIncl _ _) = _
    rw [TensorProduct.range_mapIncl, TensorProduct.range_map]
  rw [hr]
  constructor
  · rintro ⟨u,rfl⟩ y
    rw [hom_through]
    exact ⟨homTensorHomEquiv K S T S T u y,rfl⟩
  · intro hz
    let H := homTensorHomEquiv K S T W X z
    let inc := TensorProduct.mapIncl S T
    have hi : Function.Injective inc :=
      Module.Flat.tensorProduct_mapIncl_injective_of_right S T
    let e := LinearEquiv.ofInjective inc hi
    let H' := e.symm.toLinearMap.comp (H.codRestrict (Box S T) hz)
    have hproj : inc.comp H' = H := by
      apply LinearMap.ext
      intro x
      exact congrArg Subtype.val (e.apply_symm_apply (H.codRestrict (Box S T) hz x))
    refine ⟨(homTensorHomEquiv K S T S T).symm H', ?_⟩
    apply (homTensorHomEquiv K S T W X).injective
    rw [hom_through, LinearEquiv.apply_symm_apply]
    exact hproj

/-- For faithful local restrictions f and g, every action in the full
tensor of local operators that preserves a product slice belongs to
the tensor product of the corresponding preserving spaces. -/
theorem actual_preserving_tensor (S : Submodule K W) (T : Submodule K X)
    (f : M →ₗ[K] (S →ₗ[K] W)) (g : N →ₗ[K] (T →ₗ[K] X))
    (hf : Function.Injective f) (hg : Function.Injective g) (z : M ⊗[K] N) :
    (∀ y : S ⊗[K] T, homTensorHomEquiv K S T W X (TensorProduct.map f g z) y ∈ Box S T) ↔
      z ∈ Box ((through S).range.comap f) ((through T).range.comap g) := by
  rw [← actual_target]
  change z ∈ (Box (through S).range (through T).range).comap (TensorProduct.map f g) ↔ _
  rw [box_comap f g hf hg]

end Finite

end CatalyticCodes.RestrictionTensor

#print axioms CatalyticCodes.RestrictionTensor.actual_preserving_tensor
