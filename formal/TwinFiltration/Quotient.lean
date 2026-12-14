import TwinFiltration.General
import LayerCriterion.Section

/-! One linear postprocessor recovers the whole quotient by the
zero-box image from the corner of the refined quotient maps. -/
namespace TwinFiltration.Tensor
open LayerPacking Submodule
open Function
noncomputable section
universe w v j
variable {ι : Type j} [Fintype ι] {X : ι → Type v} [∀ i, AddCommGroup (X i)]
  {W : Type w} [AddCommGroup W] {p m l d t u e n : ℕ}
  {T : MultilinearMap ℤ X W} {U : ∀ i, Submodule ℤ (X i)} {x y : ∀ i, X i}

open SlidingPencil MixedSubstitution
open LayerCriterion BiasCompression
open PiTensorProduct

def box_image (U : ∀ i, Submodule ℤ (X i)) : Submodule ℤ (PiTensorProduct ℤ X) :=
  span ℤ {z | ∃ x : ∀ i, X i, (∀ i, x i ∈ U i) ∧ z = tprod ℤ x}

omit [Fintype ι] in
lemma quotient_vanish (U : ∀ i, Submodule ℤ (X i)) :
    Vanishes (lift.symm (box_image U).mkQ) U := by
  let F := lift.symm (box_image U).mkQ
  have e : lift F = (box_image U).mkQ := LinearEquiv.apply_symm_apply _ _
  intro x hx
  change F x = 0
  rw [←lift.tprod,e]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (subset_span ⟨x,hx,rfl⟩)

theorem one_decoder (hu : 0 < u) (hk : Fintype.card ι ≤ 2*u)
    (U : ∀ i, Submodule ℤ (X i)) (q : ι → ℕ) [∀ i, Finite (X i ⧸ U i)]
    (c : ∀ i, vol (X i ⧸ U i) ≤ (2:ℝ)^(q i)*Real.log 2) :
    ∃ K : ∀ i, Submodule ℤ (X i), (∀ i, K i ≤ U i) ∧
      (∀ i, Finite (X i ⧸ K i)) ∧
      (∀ i, vol (X i ⧸ K i) ≤ cost u (q i) * vol (X i ⧸ U i)) ∧
      ∃ d : Ports (fun i => (K i).mkQ) →ₗ[ℤ] (PiTensorProduct ℤ X ⧸ box_image U),
        d.comp (corner fun i => (K i).mkQ) = (box_image U).mkQ := by
  obtain ⟨K,ku,fk,ck,h⟩ := all_forms.{max j v} hu hk U q c
  obtain ⟨d,hd⟩ := slices_factor _ (h _ (quotient_vanish U))
  exact ⟨K,ku,fk,ck,d,hd.trans (LinearEquiv.apply_symm_apply _ _)⟩

#print axioms one_decoder

end
end TwinFiltration.Tensor
