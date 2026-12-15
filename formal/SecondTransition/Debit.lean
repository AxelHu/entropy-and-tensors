import SecondTransition.Rows

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

/-- Lost revenue at a fresh direction, if all deficit at old
directions is charged at the current contact w. -/
def debit (h : ℕ) (w x e : ℝ) := x - ranked h w x e + e*w

def factor (h : ℕ) := (h+1+2:ℝ)*(h+1)*(h:ℝ)^2

lemma factor_pos (hh : 2 ≤ h) : 0 < factor h := by
  have : 0 < h := by omega
  unfold factor
  positivity

lemma debit_bound (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1-x) :
    min x (1-ranked h w x e) ≤ factor h * debit h w x e := by
  have hu := interpolate hh hw hwx hx he he' zero_le_one
    (by exact_mod_cast (show 1 ≤ h by omega) : (1:ℝ) ≤ h)
  rw [one_mul,min_eq_right (show 1-w ≤ 1 by linarith)] at hu
  have ht := margin_product hw hwx hx he' hh
  dsimp only at hu ht
  have hv := pow_le_one₀ hw (hwx.trans hx) (n := h)
  have hw' := terms_ge hw hwx hx h
  have hx' : 0 ≤ 1-ranked h w x e := by
    have hm := mul_le_mul_of_nonneg_right he' (show 0 ≤ (h+1:ℝ)*w^h by positivity)
    have hn := mul_le_mul_of_nonneg_left (add_le_add hv hw') (sub_nonneg.mpr hx)
    unfold ranked
    linarith only [hm,hn,terms_geom x h]
  have hc : (h-1:ℝ)*x*(1-ranked h w x e) ≤ (h+1:ℝ)*(h:ℝ)^2 * debit h w x e := by
    apply hu.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold debit ranked
    linarith only [mul_le_mul_of_nonneg_right he' (pow_nonneg hw h)]
  have hd := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ h-1 by
    linarith [show (2:ℝ) ≤ h by exact_mod_cast hh])
    (mul_nonneg (hw.trans hwx) hx')
  have hc' : x*(1-ranked h w x e) ≤ (h+1:ℝ)*(h:ℝ)^2 * debit h w x e :=
    le_trans (by linarith only [hd]) hc
  refine ht.trans ?_
  unfold factor
  unfold ranked at hc'
  linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ (h+1+2:ℝ) by positivity)]

lemma cap_shift (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x)
    (he : 0 ≤ e) (he' : e ≤ 1-x) (hp : 3/4 ≤ p) (hδ : 0 ≤ δ) :
    e*(1-max 0 (1-B-δ)-price p h w) ≤
    e*max 0 (B-price p h w)+4*δ*x := by
  rcases le_total w (1/4) with hq|hq
  · have ht := mul_nonpos_of_nonneg_of_nonpos he
      (show 1-max 0 (1-B-δ)-price p h w ≤ 0 by
       linarith only [price_small hh hw hq hp,le_max_left 0 (1-B-δ)])
    exact ht.trans (add_nonneg (mul_nonneg he (le_max_left ..))
      (mul_nonneg (by positivity) (hw.trans hwx)))
  have ht := mul_le_mul_of_nonneg_left
    (show 1-max 0 (1-B-δ)-price p h w ≤ max 0 (B-price p h w)+δ by
     linarith only [le_max_right 0 (1-B-δ),le_max_right 0 (B-price p h w)]) he
  linarith only [ht,mul_le_mul_of_nonneg_right (show e ≤ 4*x by linarith) hδ]

lemma discounted_row (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : d+e = 1-x) (hp : 3/4 ≤ p)
    (hδ : 0 ≤ δ) :
    ranked h w x e - x - e*max 0 (1-B-δ) + (1-p)*debit h w x e ≤
      gain p h w B d e + 4*δ*x := by
  have h1 := cap_shift (B := B) hh hw hwx he (by linarith only [hd,hc]) hp hδ
  have h2 := mul_nonneg (show 0 ≤ p by linarith)
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr (terms_mono h hw hwx)))
  have h3 := congrArg (p*·) (gain_identity (h := h) (w := w) (B := B) hc)
  unfold gain debit
  unfold price at h1 ⊢
  linarith only [h1,h2,h3]


end SecondTransition
end
