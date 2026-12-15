import SimilarityDimension.Shadow

/-! Changing between two quotient observations and their common refinement. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (V W : Submodule ℝ E)

lemma angle_bound : ∃ R : ℕ, ∀ x : E, ‖shadow V x‖ ≤ finrank ℝ E →
    ‖shadow W x‖ ≤ finrank ℝ E → ‖shadow (V ⊓ W) x‖ ≤ (R:ℝ) := by
  let S := V ⊓ W
  let F : E →ₗ[ℝ] ((E × E) × E) :=
    ((shadow V).toLinearMap.prod (shadow W).toLinearMap).prod S.starProjection.toLinearMap
  have hf (x) : F x = ((shadow V x,shadow W x), S.starProjection x) := rfl
  have hz : F.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    rw [hf] at hx
    have hv := (zero_shadow V).mp (Prod.mk.inj (Prod.mk.inj hx).1).1
    have hw := (zero_shadow W).mp (Prod.mk.inj (Prod.mk.inj hx).1).2
    have hs : x ∈ S := ⟨hv,hw⟩
    have he : S.starProjection x = 0 := (Prod.mk.inj hx).2
    rwa [starProjection_eq_self_iff.mpr hs] at he
  obtain ⟨G,hG⟩ := LinearMap.exists_leftInverse_of_injective F hz
  let T := G.toContinuousLinearMap
  obtain ⟨R,hR⟩ := exists_nat_gt (‖T‖ * finrank ℝ E)
  refine ⟨R,fun x hv hw => ?_⟩
  have he : T (F (shadow S x)) = shadow S x := LinearMap.congr_fun hG _
  have h : ‖F (shadow S x)‖ ≤ finrank ℝ E := by
    have hh : S.starProjection (shadow S x) = 0 := by
      rw [shadow,starProjection_orthogonal_val,map_sub,
        starProjection_eq_self_iff.mpr (S.starProjection_apply_mem _),sub_self]
    rw [hf,Prod.norm_def,Prod.norm_def]
    simp only [hh,norm_zero,shadow_smaller (show S ≤ V from inf_le_left),
      shadow_smaller (show S ≤ W from inf_le_right)]
    exact max_le (max_le hv hw) (Nat.cast_nonneg _)
  rw [←he]
  exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans hR.le)

end SimilarityDimension
