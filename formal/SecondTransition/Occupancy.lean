import SecondTransition.Rows

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma old_cost (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : d+e = 1-x) :
    d+e*(1-w) ≤ 1-ranked h w x e := by
  have h1 := price_floor hh hw (hwx.trans hx) zero_le_one
  rw [price_one] at h1
  have h2 := gain_identity (B := 0) (w := w) (h := h) hc
  have h3 := terms_mono h hw hwx
  linarith only [h2,hc,mul_le_mul_of_nonneg_left h1 he,
    mul_nonneg hd (terms_nonneg h hw),mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h3)]

lemma cost_paid {z a m : ℝ} (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : d+e = 1-x)
    (hm : 1 ≤ m) (hb : B ≤ m*(1-w)) (hz : z ≤ ranked h w x e + a*x) :
    z-x-e*max 0 (1-B-δ) ≤ (m-1)*(1-z)+m*a*x + e*δ := by
  have h0 := old_cost hh hw hwx hx hd he hc
  have h1 : d+e*(1-w) ≤ 1-z+a*x := by linarith only [h0,hz]
  linarith only [hc,mul_le_mul_of_nonneg_left h1 (show 0 ≤ m by linarith),
    mul_le_mul_of_nonneg_left hb he,mul_le_mul_of_nonneg_right hm hd,
    mul_le_mul_of_nonneg_left (le_max_right 0 (1-B-δ)) he]

lemma blend {S X Y a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (h1 : S ≤ -a*X) (h2 : S ≤ m*X-Y/2) :
    (m+a+1)*S ≤ -a*(X+Y/2) := by
  linarith only [mul_le_mul_of_nonneg_left h1 (add_nonneg hm zero_le_one),
    mul_le_mul_of_nonneg_left h2 ha.le]


end SecondTransition
end
