import PlanarStar.Order

open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 680000

lemma sin_far {t : ℝ} (h : π < t) (h' : t < 2*π) : sin t < 0 := by
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < 2*π-t by linarith) (by linarith)
  rw [sin_two_pi_sub] at hs
  linarith

lemma sin_far' {t : ℝ} (h : π ≤ t) (h' : t < 2*π) : sin t ≤ 0 := by
  rcases eq_or_lt_of_le h with rfl|h
  · rw [sin_pi]
  · exact (sin_far h h').le

lemma Qualified.triple {f : ℝ → ℝ} (hf : Qualified f) {p q r a b c : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hqr : q < r) (hr : r < 2*π)
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c)
    (hx : a*cos p + b*cos q + c*cos r = 0)
    (hy : a*sin p + b*sin q + c*sin r = 0) :
    0 ≤ a*f p + b*f q + c*f r := by
  have h₁ : b*sin (q-p) + c*sin (r-p) = 0 := by
    rw [sin_sub,sin_sub]; linear_combination cos p * hy - sin p * hx
  have h₂ : a*sin (q-p) - c*sin (r-q) = 0 := by
    rw [sin_sub,sin_sub]; linear_combination sin q * hx - cos q * hy
  have h₃ : a*sin (r-p) + b*sin (r-q) = 0 := by
    rw [sin_sub,sin_sub]; linear_combination sin r * hx - cos r * hy
  have hv : q-p < π := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos hb (sin_far' he (by linarith)),
      mul_neg_of_pos_of_neg hc (sin_far (by linarith : π < r-p) (by linarith))]
  have hu : r-q < π := by
    by_contra! he
    linarith [mul_nonpos_of_nonneg_of_nonpos hb (sin_far' he (by linarith)),
      mul_neg_of_pos_of_neg ha (sin_far (by linarith : π < r-p) (by linarith))]
  have hq := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hpq) hv
  have hw : π ≤ r-p := by
    by_contra! he
    linarith [mul_nonneg hb hq.le,
      mul_pos hc (sin_pos_of_pos_of_lt_pi (by linarith : 0 < r-p) he)]
  have h := hf p q r hp hpq hqr hr hu.le hv.le hw
  apply nonneg_of_mul_nonneg_right _ hq
  linear_combination c*h - f p*h₂ - f q*h₁

lemma Qualified.pair {f : ℝ → ℝ} (hf : Qualified f) {p r a c : ℝ}
    (hp : 0 ≤ p) (hpr : p < r) (hr : r < 2*π)
    (ha : 0 < a) (hc : 0 < c)
    (hx : a*cos p + c*cos r = 0)
    (hy : a*sin p + c*sin r = 0) :
    0 ≤ a*f p + c*f r := by
  simpa using hf.triple (q:=(p+r)/2) hp (by linarith) (by linarith)
    hr ha (le_refl 0) hc (by simpa) (by simpa)

lemma sort_three {s : Finset ℝ} (h : s.card = 3) :
    ∃ p q r, p < q ∧ q < r ∧ s = {p,q,r} := by
  obtain ⟨p,q,r,h₁,h₂,h₃,rfl⟩ := card_eq_three.mp h
  rcases lt_or_gt_of_ne h₁ with h₁|h₁ <;>
    rcases lt_or_gt_of_ne h₂ with h₂|h₂ <;>
    rcases lt_or_gt_of_ne h₃ with h₃|h₃
  · exact ⟨p,q,r,h₁,h₃,rfl⟩
  · exact ⟨p,r,q,h₂,h₃,by ext; simp;tauto⟩
  · linarith
  · exact ⟨r,p,q,h₂,h₁,by ext; simp;tauto⟩
  · exact ⟨q,p,r,h₁,h₂,by ext; simp;tauto⟩
  · linarith
  · exact ⟨q,r,p,h₃,h₂,by ext; simp;tauto⟩
  · exact ⟨r,q,p,h₃,h₁,by ext; simp;tauto⟩

lemma sort_two {s : Finset ℝ} (h : s.card = 2) :
    ∃ p r, p < r ∧ s = {p,r} := by
  obtain ⟨p,r,h₁,rfl⟩ := card_eq_two.mp h
  rcases lt_or_gt_of_ne h₁ with h₁|h₁
  · exact ⟨p,r,h₁,rfl⟩
  · exact ⟨r,p,h₁,by ext; simp;tauto⟩

lemma Qualified.small {f : ℝ → ℝ} (hf : Qualified f)
    (s : Finset ℝ) (w : ℝ → ℝ)
    (hp : ∀ i ∈ s, 0 < w i) (hr : ∀ i ∈ s, i ∈ Set.Ico 0 (2*π))
    (hx : ∑ i ∈ s, w i*cos i = 0) (hy : ∑ i ∈ s, w i*sin i = 0)
    (hs : s.card ≤ 3) : 0 ≤ ∑ i ∈ s, w i*f i := by
  rcases show s.card=0 ∨ s.card=1 ∨ s.card=2 ∨ s.card=3 by omega with e|e|e|e
  · simp [card_eq_zero.mp e]
  · obtain ⟨p,rfl⟩ := card_eq_one.mp e
    have h := (hp p (by simp)).ne'
    simp [h] at hx hy
    have ha := sin_sq_add_cos_sq p
    simp [hx,hy] at ha
  · obtain ⟨p,r,hpr,rfl⟩ := sort_two e
    simp [hpr.ne] at hx hy ⊢
    exact hf.pair (hr _ (by simp)).1 hpr (hr _ (by simp)).2
      (hp _ (by simp)) (hp _ (by simp)) hx hy
  · obtain ⟨p,q,r,hpq,hqr,rfl⟩ := sort_three e
    simp [hpq.ne,hqr.ne,(hpq.trans hqr).ne,← add_assoc] at hx hy ⊢
    exact hf.triple (hr _ (by simp)).1 hpq hqr (hr _ (by simp)).2
      (hp _ (by simp)) (hp _ (by simp)).le (hp _ (by simp)) hx hy

end PlanarStar
