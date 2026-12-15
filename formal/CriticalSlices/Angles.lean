import CriticalSlices.Guards

/-! Extract a uniformly transverse basis of lines for any initial spin. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {B : Type u} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open Submodule

lemma cross_lines {T : Submodule ℝ E} {v z : E} (hv : v ∈ Tᗮ) (hn : ‖v‖ = 1)
    (hz : ‖z‖ = 1) {c : ℝ} (hc : 0 < c) (hh : c ≤ |⟪z,v⟫|) :
    finrank ℝ (T ⊔ ℝ ∙ z : Submodule ℝ E) = finrank ℝ T + 1 ∧
    ∀ x : E, ‖x‖ ≤ (‖shadow (ℝ ∙ z) x‖+‖shadow T x‖)/c + ‖shadow (ℝ ∙ z) x‖ := by
  have hn' : z ∉ T := by
    intro h
    rw [(mem_orthogonal _ _).mp hv _ h,abs_zero] at hh
    exact hc.not_ge hh
  constructor
  · have he : T ⊓ (ℝ ∙ z) = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy.2
      by_cases ha : a = 0
      · simp [ha]
      exact (hn' (by simpa [ha] using T.smul_mem a⁻¹ hy.1)).elim
    have h := T.finrank_sup_add_finrank_inf_eq (ℝ ∙ z)
    rwa [he,finrank_bot,add_zero,finrank_span_singleton
      (show z ≠ 0 from fun h => hn' (h.symm ▸ T.zero_mem))] at h
  intro x
  let L := ℝ ∙ z
  have h₁ : |⟪x,v⟫| ≤ ‖shadow T x‖ := by
    have e := (mem_orthogonal _ _).mp hv _ (T.starProjection_apply_mem x)
    have h₁ := abs_real_inner_le_norm (shadow T x) v
    rw [hn,mul_one] at h₁
    exact le_trans (le_of_eq (by rw [←split_shadow T x,inner_add_left,e,zero_add,split_shadow T x])) h₁
  have h₂ : |⟪shadow L x,v⟫| ≤ ‖shadow L x‖ := by
    simpa [hn] using abs_real_inner_le_norm (shadow L x) v
  have hb := norm_add_le (L.starProjection x) (shadow L x)
  rw [split_shadow] at hb
  refine hb.trans (add_le_add ?_ le_rfl)
  obtain ⟨a,ha⟩ := mem_span_singleton.mp (L.starProjection_apply_mem x)
  rw [le_div_iff₀ hc,←ha,norm_smul,Real.norm_eq_abs,hz,mul_one]
  apply (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans
  rw [←abs_mul,←real_inner_smul_left,ha,←drop_shadow,inner_sub_left]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (add_comm _ _))

variable {A : Type u} [Fintype A] (D : SIFS A E)

lemma frames_for {z : E} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r) :
    ∃ H : Finset (List A), ∃ R : ℝ, finrank ℝ (sweep D z)*r ≤ R ∧
      ∀ g ∈ D.K, Frames (sweep D z)
        (fun w : H => turn (ℝ ∙ z) (g * D.rot w)) r R := by
  obtain ⟨H,c,hc,h⟩ := guards D z
  let m := (finrank ℝ (sweep D z):ℝ)*r
  refine ⟨H,max m ((2*r+2*m)/c+2*r),le_max_left _ _,?_⟩
  intro g hg T ht
  obtain ⟨v,hv,hn,he⟩ := unit_away ht
  obtain ⟨w,hw,hh⟩ := h g hg v hv he
  let U := g * D.rot w
  have hm : U⁻¹ z ∈ sweep D z := spin_mem D z (D.K.inv_mem (D.K.mul_mem hg (D.rot_mem _)))
  have hu : turn (ℝ ∙ z) U = ℝ ∙ (U⁻¹ z) := by
    ext x
    rw [turn_mem,mem_span_singleton,mem_span_singleton]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,by simpa using congrArg (fun y => U.symm y) ha⟩
    rintro ⟨a,rfl⟩
    exact ⟨a,by change a • z = U (a • U.symm z);simp⟩
  obtain ⟨h₁,h₂⟩ := cross_lines hn he (z:=U⁻¹ z) (by simpa using hz) hc hh
  refine ⟨⟨w,hw⟩,?_⟩
  dsimp only
  unfold U at hu
  simp only [hu]
  refine ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hm),
    (congrArg (fun L : Submodule ℝ E => finrank ℝ (T ⊔ L : Submodule ℝ E)) hu).trans h₁,
    fun x h₃ h₄ => (h₂ x).trans ?_⟩
  apply le_trans _ (le_max_right _ _)
  have ht' : ‖shadow T x‖ ≤ 2*m := by
    refine h₄.trans ?_
    unfold m
    gcongr
    exact Submodule.finrank_mono ht.le
  gcongr

end FixedSlices
