import PlanarStar.Tilt

open Real Finset Filter Topology
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι]

lemma chord_tri (u v w : ℝ) : chord u w ≤ chord u v + chord v w := by
  have h (a b : ℝ) : |sin (a+b)| ≤ |sin a|+|sin b| := by
    rw [sin_add]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  simp only [chord,show (u-w)/2 = (u-v)/2+(v-w)/2 by ring]
  linarith [h ((u-v)/2) ((v-w)/2)]

lemma chord_diff (u v w : ℝ) : |chord u w - chord v w| ≤ chord u v := by
  have he := chord_tri v u w
  rw [chord_comm v u] at he
  rw [abs_le];constructor <;> linarith [chord_tri u v w]

lemma cos_diff (u v w : ℝ) : |cos (u-w)-cos (v-w)| ≤ 2*chord u v := by
  have he : cos (u-w)-cos (v-w) = -(chord u w - chord v w)*(chord u w + chord v w)/2 := by
    linarith [chord_sq u w,chord_sq v w]
  rw [he,abs_div,abs_mul,abs_neg,abs_of_nonneg
      (add_nonneg (chord_bounds u w).1 (chord_bounds v w).1)]
  norm_num
  nlinarith [mul_le_mul (chord_diff u v w)
    (add_le_add (chord_bounds u w).2 (chord_bounds v w).2)
    (add_nonneg (chord_bounds u w).1 (chord_bounds v w).1) (chord_bounds u v).1]

lemma K_diff (u v w : ℝ) : |K u w - K v w| ≤ 3*chord u v := by
  rw [show K u w - K v w = -(chord u w - chord v w)-(2*C/3)*(cos (u-w)-cos (v-w))
      from by unfold K;ring]
  apply le_trans (abs_sub _ _)
  rw [abs_neg,abs_mul,abs_of_pos (show 0 < 2*C/3 by have := C_pos;positivity)]
  nlinarith [chord_diff u v w,cos_diff u v w,
    mul_le_of_le_one_left (abs_nonneg (cos (u-w)-cos (v-w)))
      (show 2*C/3 ≤ 1 by linarith [C_bounds.2])]

lemma field_diff (x a : ι → ℝ) (z : Vec 2) :
    ∃ M : ℝ, ∀ u v, |field x a z u - field x a z v| ≤ M*chord u v := by
  refine ⟨(∑ i, |a i| * 3) + (2/3)*(2*|z 0|+2*|z 1|),?_⟩
  intro u v
  have hp : |potential x a u - potential x a v| ≤ (∑ i, |a i| * 3)*chord u v := by
    rw [potential,potential,← sum_sub_distrib,sum_mul]
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply sum_le_sum;intro i _
    rw [← mul_sub,abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (K_diff _ _ _) (abs_nonneg _)
  have hz : |dot z u-dot z v| ≤ (2*|z 0|+2*|z 1|)*chord u v := by
    have hc := cos_diff u v 0
    have hs := cos_diff u v (π/2)
    simp [cos_sub] at hc hs
    rw [dot_eq,dot_eq,show cos u*z 0+sin u*z 1-(cos v*z 0+sin v*z 1) =
      (cos u-cos v)*z 0+(sin u-sin v)*z 1 by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul]
    linarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (z 0)),
      mul_le_mul_of_nonneg_right hs (abs_nonneg (z 1))]
  unfold field
  rw [sub_sub_sub_comm,← mul_sub]
  apply le_trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2/3)]
  linarith

lemma cont_quot {T : Type*} [TopologicalSpace T] (x a : ι → ℝ) (z : Vec 2)
    {u v : T → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous fun t => (field x a z (u t)-field x a z (v t))^2/chord (v t) (u t) := by
  have hc : Continuous fun t => chord (v t) (u t) := by unfold chord;fun_prop
  have hf : Continuous (field x a z) := by
    change Continuous fun t => field x a z t
    simp only [field,potential,K,chord,dot_eq]
    fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  by_cases he : chord (v t) (u t) = 0
  · obtain ⟨M,hM⟩ := field_diff x a z
    simp only [ContinuousAt,he,div_zero]
    have hl : Tendsto (fun r => M^2*chord (v r) (u r)) (𝓝 t) (𝓝 0) := by
      simpa [he] using ((continuous_const (y:=M^2)).mul hc).tendsto t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl ?_ ?_
    · exact fun r => div_nonneg (sq_nonneg _) (chord_bounds _ _).1
    intro r
    dsimp
    rcases eq_or_lt_of_le (chord_bounds (v r) (u r)).1 with hh|hh
    · simp [← hh]
    rw [div_le_iff₀ hh]
    have hm := hM (u r) (v r)
    rw [chord_comm] at hm
    have hb := pow_le_pow_left₀ (abs_nonneg _) hm 2
    rw [sq_abs,mul_pow] at hb
    linarith
  exact (((hf.comp hu).sub (hf.comp hv)).pow 2).continuousAt.div hc.continuousAt he

end PlanarStar
