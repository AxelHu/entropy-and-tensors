import FactorialThreshold.Bracket

noncomputable section
namespace FactorialThreshold
open scoped Classical
variable {x w e b : ℝ} {h : ℕ}


lemma high_margin {H S : ℝ}
    (hh : 2 ≤ H) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ H) (hs : S ≤ H+1)
    (ha : H*(1-w) ≤ 1 → H*(1-w) ≤ S)
    (hc : 1 ≤ H*(1-w) → x*(H*(1-w)-1) ≤ (H-1)*(S-1)) :
    (H-b)*x*S ≤ (H+1)*H^2*(S-min 1 (b*(1-w))) := by
  let T := S-min 1 (b*(1-w))
  have h0 := hw.trans hwx
  have h1 : 0 ≤ H := by linarith
  have h2 : S-b*(1-w) ≤ T := sub_le_sub_left (min_le_right ..) _
  have h3 : S-1 ≤ T := sub_le_sub_left (min_le_left ..) _
  rcases le_total (H*(1-w)) 1 with h|h
  · have h4 := ha h
    have h5 : 0 ≤ S := (mul_nonneg h1 (sub_nonneg.mpr (hwx.trans hx))).trans h4
    have h6 : (H-b)*S ≤ H*T := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 h1,mul_le_mul_of_nonneg_left h4 hb]
    have h7 : 0 ≤ T := by
      by_contra! he
      exact (not_lt_of_ge ((mul_nonneg (sub_nonneg.mpr hb') h5).trans h6))
        (mul_neg_of_pos_of_neg (by linarith) he)
    change _ ≤ _ * T
    calc
      _ ≤ (H-b)*S := by
        nlinarith only [mul_le_mul_of_nonneg_right hx (mul_nonneg (sub_nonneg.mpr hb') h5)]
      _ ≤ H*T := h6
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ H*H^2 by positivity]) h7
  have h4 : 0 ≤ S-1 := nonneg_of_mul_nonneg_right
    ((mul_nonneg h0 (sub_nonneg.mpr h)).trans (hc h)) (by linarith)
  have h5 := h4.trans h3
  have h6 : x*(H*(1-w)-1) ≤ (H-1)*T :=
    (hc h).trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h7 : 1-b*(1-w) ≤ T := by linarith only [h2,h4]
  have h8 : (H-b)*x ≤ H^2*T := by
    have u : b*(H-1)+H*x ≤ H^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ H-1 by linarith),
        mul_le_mul_of_nonneg_left hx h1]
    nlinarith only [mul_le_mul_of_nonneg_left h6 hb, mul_le_mul_of_nonneg_left h7
      (mul_nonneg h1 h0),mul_le_mul_of_nonneg_right u h5]
  change _ ≤ _ * T
  nlinarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg (sub_nonneg.mpr hb') h0),
    mul_le_mul_of_nonneg_left h8 (show 0 ≤ H+1 by linarith)]

lemma low_margin (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hb : 0 ≤ b) (hb' : b ≤ h) :
    (h-b)*x*(1+terms x h) ≤ (h+1)*(h:ℝ)^2*(terms x h-b*w^h) := by
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hx0 := hw.trans hwx
  have h1 := terms_ge hw hwx hx h
  have h2 := terms_first hx0 (show 0 < h by omega)
  have h3 := terms_le hx0 hx h
  have h4 : (h-b)*x ≤ h*(terms x h-b*w^h) := by
    nlinarith only [mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hb'),mul_le_mul_of_nonneg_left h1 hb]
  have h5 : 0 ≤ terms x h-b*w^h :=
    nonneg_of_mul_nonneg_right ((mul_nonneg (sub_nonneg.mpr hb') hx0).trans h4) (by linarith)
  have h6 : (h:ℝ)+1 ≤ (h:ℝ)^2 := by nlinarith
  have h7 : (h:ℝ)*(h+1) ≤ (h+1)*(h:ℝ)^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h6 (by positivity))
    nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr hb') hx0),
    mul_le_mul_of_nonneg_left h4 (show 0 ≤ (h+1:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h7 h5]


end FactorialThreshold
end
