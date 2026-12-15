import ReuleauxGaps.Start
import ReuleauxGaps.Small

/-! The coefficient 7/25 strictly clears the one-dimensional Hardy threshold. -/
noncomputable section
open Set Real
namespace ReuleauxGaps
set_option maxHeartbeats 1000000

variable {s t : ℝ}

lemma k0_near (ht : 0 < t) (he : t ≤ 0.002) :
    0.747 ≤ K 0 t * t := by
  have h : t ∈ Ioo 0 L := ⟨ht,by linarith [L_bounds.1]⟩
  have h0 := k0_pos h
  have h1 := k0_mul h
  have hm := (abs_le.mp (Real.abs_sin_sub_sin_le L (L-t/2))).2
  rw [show L-(L-t/2) = t/2 by ring, abs_of_nonneg (show 0 ≤ t/2 by linarith)] at hm
  have h2 : 0.866 ≤ sin L := by
    rw [L,sin_pi_div_three]
    nlinarith [sqrt_nonneg 3, sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have h3 : 0.865 ≤ sin (L-t/2) := by linarith
  nlinarith [sq_nonneg (sin (L-t/2) - 0.865), mul_le_mul_of_nonneg_left (d_le ht.le) h0]

lemma k_drop (hs : 0 < s) (hb : s ≤ 0.002) (ht : 0 < t) (he : t ≤ 0.002) :
    0.76 * (min s t / t) * K 0 t ≤ K 0 t - K s t := by
  have h : t ∈ Ioo 0 L := ⟨ht, by linarith [L_bounds.1]⟩
  have hl : s ≤ L := by linarith [L_bounds.1]
  have ha := d_pos ht (by linarith [L_bounds.1] : t ≤ 2*L)
  have hr := ha.trans_le (D_start hs hl h)
  have hc := ratio_cube (div_nonneg (le_min hs.le ht.le) ht.le)
     ((div_le_one ht).mpr (min_le_right s t)) ha hr.le
     ((ratio_distance hs hb ht he).trans_eq (D_sq hs hl h).symm)
  have hd := mul_le_mul_of_nonneg_left hc (k0_pos h)
  have h1 : K 0 t * d t ^ 3 = K s t * D s t ^ 3 := by
    rw [K,K,D_zero h,div_mul_cancel₀ _ (pow_ne_zero _ ha.ne'),
      div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  refine le_of_mul_le_mul_right ?_ (show 0 < D s t ^ 3 by positivity)
  linarith

theorem local_kernel (hs : 0 < s) (hb : s ≤ 0.002) (ht : 0 < t) (he : t ≤ 0.002) :
    (7/25)*min s t/t^2 ≤ W s t := by
  have h : t ∈ Ioo 0 L := ⟨ht,by linarith [L_bounds.1]⟩
  have hm := lt_min hs ht
  have ha := mul_le_mul_of_nonneg_right (k_drop hs hb ht he) (sq_nonneg t)
  rw [show 0.76*(min s t/t)*K 0 t*t^2 = 0.76*min s t*(K 0 t*t) by field_simp] at ha
  have hp : s*t^2 ≤ min s t*(0.002)^2 := by
    rcases le_total s t with heq|heq
    · rw [min_eq_left heq];gcongr
    · rw [min_eq_right heq,show s*t^2 = t*(s*t) by ring,sq (0.002:ℝ)];gcongr
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left (k0_near ht he) hm.le,
            mul_le_mul_of_nonneg_right (W_lower hs hb h) (sq_nonneg t)]
