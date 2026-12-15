import FactorialThreshold.Endpoint

noncomputable section
namespace FactorialThreshold
open scoped Classical
variable {x w e b : ℝ} {h : ℕ}


lemma interpolate (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1-x) (hb : 0 ≤ b) (hb' : b ≤ h) :
    let k := (h+1:ℝ)
    let v := x^(h+1) + k*e*w^h
    (h-b)*x*(1-v) ≤ k*(h:ℝ)^2 *
      (x - x^(h+1) + (1-min 1 (b*(1-w)))*e - b*(1-x)*w^h - (k-b)*e*w^h) := by
  obtain ⟨hs,ha,hc⟩ := bracket_estimates hh hw hwx hx
  have h0 := low_margin hh hw hwx hx hb hb'
  have h1 := high_margin (by exact_mod_cast hh : (2:ℝ) ≤ h) hw hwx hx hb hb' hs ha hc
  dsimp only
  rw [show x^(h+1) = 1-(1-x)*(1+terms x h) by linarith only [terms_geom x h]]
  unfold topMass at h1
  nlinarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr he'),
    mul_le_mul_of_nonneg_left h1 he]

lemma margin_product (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (he' : e ≤ 1-x) (hh : 2 ≤ h) :
    let k := (h+1:ℝ)
    let v := x^(h+1) + k*e*w^h
    min x (1-v) ≤ (k+2)*x*(1-v) := by
  let k := (h+1:ℝ)
  let v := x^(h+1) + k*e*w^h
  have hx0 := hw.trans hwx
  have hw1 := hwx.trans hx
  have hk : 0 ≤ k := by unfold k;positivity
  have hu : 0 ≤ 1-v := by
    have a := terms_ge hw hwx hx h
    have c := pow_le_one₀ hw hw1 (n := h)
    have y : k*w^h ≤ 1+terms x h := by unfold k;nlinarith only [a,c]
    unfold v
    nlinarith only [terms_geom x h,mul_le_mul_of_nonneg_left y (sub_nonneg.mpr hx),
      mul_le_mul_of_nonneg_right he' (mul_nonneg hk (pow_nonneg hw h))]
  have hv : v ≤ (k+1)*x := by
    have hw' : w^h ≤ x := by
      have p : w^h ≤ w^1 := pow_le_pow_of_le_one hw hw1 (by omega)
      rw [pow_one] at p
      exact p.trans hwx
    have hx' : x^(h+1) ≤ x^1 := pow_le_pow_of_le_one hx0 hx (by omega)
    rw [pow_one] at hx'
    have hh1 : e*w^h ≤ x := (mul_le_of_le_one_left (pow_nonneg hw h)
      (show e ≤ 1 by linarith)).trans hw'
    unfold v
    nlinarith only [hx',mul_le_mul_of_nonneg_left hh1 hk]
  have hm : 0 ≤ min x (1-v) := le_min hx0 hu
  change min x (1-v) ≤ (k+2)*x*(1-v)
  nlinarith only [mul_le_mul_of_nonneg_right hv hm,
    mul_le_mul_of_nonneg_left (min_le_left x (1-v)) hu,
    mul_le_mul_of_nonneg_left (min_le_right x (1-v)) (show 0 ≤ (k+1)*x by positivity)]

/-- Uniform scalar inequality for the backbone price. Explicit rational
margin (h-b)/((k+2) k h²), k=h+1. No limiting or compactness argument. -/
theorem scalar_margin (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1-x) (hb : 0 ≤ b) (hb' : b ≤ h) :
    let k := (h+1:ℝ)
    let u := x^(h+1) + k*(1-x)*w^h
    let v := x^(h+1) + k*e*w^h
    (h-b)*min x (1-v) ≤
      (k+2)*(h:ℝ)^2 * (k*(x+max 0 (1-b*(1-w))*e) - b*u - (k-b)*v) := by
  have hm := margin_product hw hwx hx he' hh
  have hi := interpolate hh hw hwx hx he he' hb hb'
  dsimp only at hm hi ⊢
  rw [show max 0 (1-b*(1-w)) = 1-min 1 (b*(1-w)) by
    rcases le_total 1 (b*(1-w)) with ha|ha
    · rw [min_eq_left ha,max_eq_left (by linarith)];ring
    rw [min_eq_right ha,max_eq_right (by linarith)]]
  nlinarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_left hi (show 0 ≤ (h+1+2:ℝ) by positivity)]


end FactorialThreshold
end
