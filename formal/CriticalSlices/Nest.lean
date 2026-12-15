import CriticalSlices.Lift

/-! The corrected Hausdorff dimension of the projection is monotone. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) {R r a : ℝ} {Y : Set E}

variable {W : Submodule ℝ E}

lemma shadow_nest (h : W ≤ V) (hb : Bornology.IsBounded Y) :
    dimH (shadow W '' Y) + finrank ℝ W ≤ dimH (shadow V '' Y) + finrank ℝ V
    := by
  let T := V ⊓ Wᗮ
  have hu : W ⊔ T = V := by
    refine le_antisymm (sup_le h inf_le_left) ?_
    intro x hx
    refine Submodule.mem_sup.mpr ⟨_,W.starProjection_apply_mem x,shadow W x,
      ⟨?_,Wᗮ.starProjection_apply_mem x⟩,split_shadow _ _⟩
    apply (zero_shadow V).mp
    rw [shadow_smaller h]
    exact (zero_shadow V).mpr hx
  have hd : W ⊓ T = ⊥ := (W.orthogonal_disjoint.mono_right inf_le_right).eq_bot
  have ht := W.finrank_sup_add_finrank_inf_eq T
  rw [hu,hd,finrank_bot,add_zero] at ht
  have he : shadow T '' (shadow W '' Y) = shadow V '' Y := by
    rw [Set.image_image]
    apply congrArg (fun g : E → E => g '' Y)
    funext x
    have hp := (Submodule.orthogonal_le h) (Vᗮ.starProjection_apply_mem x)
    calc
      shadow T (shadow W x) = shadow T (shadow V x) := by
        rw [shadow_eq]
        refine ⟨?_,Wᗮ.sub_mem (Wᗮ.starProjection_apply_mem _) hp⟩
        apply (zero_shadow V).mp
        rw [map_sub,shadow_smaller h,shadow_smaller (le_refl V),sub_self]
      _ = shadow V x := Submodule.starProjection_eq_self_iff.mpr
        (Submodule.orthogonal_le (show T ≤ V from inf_le_left) (Vᗮ.starProjection_apply_mem x))
  obtain ⟨r,hr⟩ := hb.exists_norm_le
  have ha := shadow_lift T (le_max_right r 0) (Y:=shadow W '' Y) (by
      rintro _ ⟨x,hx,rfl⟩
      exact (shadow_bound W x).trans ((hr x hx).trans (le_max_left _ _)))
  rw [he] at ha
  rw [ht,Nat.cast_add,add_comm (finrank ℝ W : ENNReal),←add_assoc]
  exact add_le_add_left ha _

end FixedSlices
