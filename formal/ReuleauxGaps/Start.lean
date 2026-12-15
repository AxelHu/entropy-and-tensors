import ReuleauxGaps.Reflect

/-! The difference kernel is strictly positive in a fixed strip. -/
noncomputable section
open Set Real
namespace ReuleauxGaps
set_option maxHeartbeats 1000000

variable {s t : ℝ}

lemma k0_mul (ht : t ∈ Ioo 0 L) :
    K 0 t * d t = sin (L-t/2)^2 := by
  have h := d_pos ht.1 (by linarith [ht.1,ht.2] : t ≤ 2*L)
  rw [K,D_zero ht]
  field_simp

lemma k0_pos (ht : t ∈ Ioo 0 L) : 0 ≤ K 0 t := by
  have h := d_pos ht.1 (by linarith [ht.1,ht.2] : t ≤ 2*L)
  rw [K,D_zero ht]
  positivity

lemma d_near (hs : 0 < s) (hb : s ≤ 0.002) (ht : t ∈ Ioc 0 (L/2)) :
    d t ^ 2 + 0.45*s*t ≤ D s t ^ 2 ∧ D s t ^ 2 < 0.28 := by
  have ht0 := ht.1
  have ht1 : t ≤ 0.525 := by linarith [ht.2,L_bounds.2]
  have hr : t ∈ Ioo 0 L := ⟨ht0,by linarith [L_bounds.1]⟩
  have ds := d_small hs (by linarith : s ≤ 0.01)
  have dst := d_short (add_pos hs ht0) (by linarith : s+t ≤ 0.6)
  have dt := d_pos ht0 (by linarith [L_bounds.1] : t ≤ 2*L)
  have hu : 0.47 ≤ r t := by linarith [r_lower ht0.le]
  rw [D_sq hs (by linarith [L_bounds.1]) hr]
  constructor
  · refine add_le_add le_rfl ?_
    calc
      _ ≤ 0.47*(0.999*s)*(0.97*t) := by nlinarith
      _ ≤ r t * d s * d (s+t) := by
        have hp : 0 < r t := by linarith
        have hsx : 0 < d s := by linarith
        have hx : 0.97*t ≤ d (s+t) := by linarith
        gcongr
  · calc
      d t ^ 2 + r t*d s*d (s+t) ≤ (0.525:ℝ)^2 + 1*0.002*0.527 := by
        have ds1 : d s ≤ 0.002 := (d_le hs.le).trans hb
        have ds2 : d (s+t) ≤ 0.527 := by linarith [d_le (add_pos hs ht0).le]
        have hrt := (r_bounds hr).2
        have hdt := (d_le ht0.le).trans ht1
        have hsr := (r_bounds hr).1
        have dst3 : 0 < d (s+t) := by linarith
        have ds3 : 0 < d s := by linarith
        gcongr
      _ < (0.28:ℝ) := by norm_num

lemma W_pos (hs : 0 < s) (hb : s ≤ 0.002) (ht : t ∈ Ioc 0 (L/2)) :
    0 < W s t := by
  have h : t ∈ Ioo 0 L := ⟨ht.1,by linarith [ht.2,ht.1]⟩
  have hl : s ≤ L := by linarith [L_bounds.1]
  have h0 := k0_pos h
  have h1 := k0_mul h
  have h2 : 1/2 ≤ K 0 t * t := by
    have he : √2/2 ≤ sin (L-t/2) := by
      rw [← sin_pi_div_four]
      have hu := ht.2
      unfold L at *
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [h.1]) (by linarith)
    have hv := mul_le_mul_of_nonneg_left (d_le ht.1.le) h0
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  obtain ⟨hlow,hupp⟩ := d_near hs hb ht
  have h3 : K s t * D s t ^ 2 ≤ K 0 t * d t ^ 2 := by
    have hd : 0 < d t := d_pos ht.1 (by linarith [h.2,h.1])
    have hD := D_start hs hl h
    have hD' := hd.trans_le hD
    rw [K,K,D_zero h]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hD (sq_nonneg (sin (L-t/2)))]
  have h4 : 0.225*s ≤ (K 0 t-K s t)*D s t^2 := by
    linarith [mul_le_mul_of_nonneg_left hlow h0, mul_le_mul_of_nonneg_right h2 hs.le]
  have h5 := sub_nonneg.mpr (K_start hs hl h)
  have h6 := mul_le_mul_of_nonneg_left hupp.le h5
  linarith [W_lower hs hb h]
