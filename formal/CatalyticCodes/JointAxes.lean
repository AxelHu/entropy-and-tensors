import CatalyticCodes.TensorCovariance
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Joint diagonalization descends to tensor factors

It is not necessary to assume the group-level equivalence is unitary.
Contract a simultaneous eigenbasis on the product to obtain a spanning
family of simultaneous eigenvectors on a factor. A basis is extracted from
that family. No spectral theorem, commutativity hypothesis, or algebraic
closure assumption is needed for this descent.
-/

open scoped TensorProduct
namespace CatalyticCodes.JointAxes

open TensorCovariance
open Module

variable {K J : Type*} [Field K]
variable {X Y W : Type*}
variable [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
variable [AddCommGroup W] [Module K W]

/-- Images of a common eigenbasis under a surjective intertwiner are a
spanning family of joint eigenvectors, possibly with zero images. -/
theorem of_surjective_intertwiner {Z : Type*}
    (b : Basis Z K X) (F : J → X →ₗ[K] X) (D : J → Y →ₗ[K] Y)
    (c : X →ₗ[K] Y) (surj : Function.Surjective c)
    (eig : J → Z → K) (hb : ∀ j z, F j (b z) = eig j z • b z)
    (hc : ∀ j, (D j).comp c = c.comp (F j)) :
    ∃ (U : Set Y) (a : Basis U K Y), ∀ j u, ∃ q : K, D j (a u) = q • a u := by
  let v (z : Z) := c (b z)
  have hs : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (c ∘ b)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr surj]
  obtain ⟨U,hU,hspan,hli⟩ := exists_linearIndependent K (Set.range v)
  let a : Basis U K Y := Basis.mk hli (by rw [Subtype.range_coe, hspan, hs])
  refine ⟨U,a,fun j u => ?_⟩
  obtain ⟨z,hz⟩ := hU u.property
  refine ⟨eig j z,?_⟩
  change D j (a u) = _
  have ha : a u = u.val := by simp [a]
  rw [ha, ← hz]
  have hcz := LinearMap.congr_fun (hc j) (b z)
  change D j (v z) = c (F j (b z)) at hcz
  rw [hcz,hb,map_smul]

/-- If the extensions by the identity have a common eigenbasis on the
whole product, the original maps have a common eigenbasis on the first
factor. Apply the theorem to the switched product for the second factor. -/
theorem factor_joint_basis {Z : Type*} (b : Basis Z K (X ⊗[K] W))
    (D : J → X →ₗ[K] X)
    (eig : J → Z → K) (hb : ∀ j z, act W (D j) (b z) = eig j z • b z)
    (φ : W →ₗ[K] K) (w : W) (hw : φ w = 1) :
    ∃ (U : Set X) (a : Basis U K X), ∀ j u, ∃ q : K, D j (a u) = q • a u := by
  refine of_surjective_intertwiner b (fun j => act W (D j)) D (contract φ) ?_ eig hb ?_
  · intro x
    refine ⟨x ⊗ₜ[K] w,?_⟩
    simp [contract, hw]
  · intro j
    exact (contract_act φ (D j)).symm

end CatalyticCodes.JointAxes

#print axioms CatalyticCodes.JointAxes.factor_joint_basis
