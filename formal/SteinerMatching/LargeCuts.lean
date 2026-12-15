import SteinerMatching.Triples

/-! The cuts with both sides of size at least five. -/
noncomputable section
namespace SteinerMatching
set_option maxHeartbeats 1200000

lemma joint_estimate {k t e D f p J : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hs : 2*t ≤ k)
    (h₁ : t*k*e/2 + (k-2*t)*k/t*J ≤ k*D)
    (h₂ : t*f+p-2*J ≤ D) :
    t/k*((k-2*t)*f+t*e) + (1-2*t/k)*p ≤ D := by
  have ho : 0 ≤ k-2*t := by linarith
  field_simp at h₁ ⊢
  linarith only [mul_le_mul_of_nonneg_left h₂ ho,h₁]

lemma many_sites {k t f e D z C : ℝ} (hf : 0 < f) (hf' : 7*f < 10)
    (hz : 0 < z) (hk : 2*t ≤ k) (ht : t = 5 ∧ 12 ≤ k ∨ 7 ≤ t)
    (he : f^2 ≤ e) (hD : t/k*((k-2*t)*f+t*e) ≤ D)
    (hc : 3*D ≤ C) : (8-4*z)*f^2 < C := by
  have hp : 5 ≤ t := by rcases ht with ⟨hh,_⟩|hh <;> linarith
  have ho : 0 < k := by linarith
  have hm : 8*k ≤ 3*t*((k-2*t)*(7/10)+t) := by
    rcases ht with ⟨hx,hy⟩|hx
    · rw [hx]; linarith
    · linarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ t by linarith),
        mul_nonneg (sub_nonneg.mpr hx) ho.le,ho]
  have ha : 7/10*f^2 ≤ f := by nlinarith
  have hv := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hk))
      (mul_le_mul_of_nonneg_left he (show 0 ≤ t by linarith))) (show 0 ≤ t by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ ho] at hD
  apply lt_of_mul_lt_mul_right _ ho.le
  linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg f),hv,hD,
    mul_le_mul_of_nonneg_right hc ho.le,show 0 < z*f^2*k by positivity]

lemma five_each {f e D z C : ℝ} (hf : 0 < f) (hz : 0 < z)
    (he : f^2 ≤ e*(1-(21/10)*z)) (hp : 3/2*(1-z)^2 ≤ f^2)
    (hD : 5/2*e ≤ D) (hc : 3*D ≤ C) (hc' : 4*D-25*z ≤ C) (h₀ : 0 < e) :
    (8-4*z)*f^2 < C := by
  have hv := mul_pos hz (sq_pos_of_pos hf)
  by_cases h : 1/30 ≤ z
  · linarith only [he,hD,hc,hv,mul_le_mul_of_nonneg_left h h₀.le,h₀]
  · have h₁ : 1 < f^2 := by nlinarith
    linarith only [hv,he,hc',hD,h₁,h,mul_pos hz h₀]

lemma not_triple {k t d z D C : ℝ} (hk : 2*t ≤ k)
    (ht : t=5 ∧ (k=10 ∨ 12 ≤ k) ∨ 7 ≤ t)
    (hd : 3 ≤ d) (hz : 0 < z) (hu : z ≤ 5/18)
    (hD : t/k*((k-2*t)*(factor d*(1-z))+t*(bill d z/(1-alpha k*z))) ≤ D)
    (hc : 3*D ≤ C) (hc' : 4*D-t*(k-t)*z ≤ C) :
    (8-4*z)*bill d z < C := by
  let f := factor d*(1-z)
  have hd' : 0 < d := by linarith
  have hf : 0 < f := mul_pos (factor_pos hd') (by linarith)
  have hk' : 6 ≤ k := by rcases ht with ⟨ha,_⟩|ha <;> linarith
  have ha := alpha_bounds hk'
  have ho : 0 < 1-alpha k*z := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2.le) hz.le]
  have hb : bill d z=f^2 := bill_factor hd'.le z
  have hf₂ : 3/2*(1-z)^2 ≤ bill d z :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by linarith : 0 < d+1)).2
      (by linarith)) (sq_nonneg _)
  have hf₃ : 7*f < 10 := by
    have hl : 2*d/(d+1) < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
    have hr : (1-z)^2 ≤ 1 := by nlinarith
    unfold bill at hb
    nlinarith [mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*d/(d+1) by positivity)]
  rw [hb] at hf₂ hD ⊢
  have he : f^2 ≤ f^2/(1-alpha k*z) := (le_div_iff₀ ho).mpr
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (mul_nonneg ha.1 hz.le)))
  rcases ht with ⟨hx,hk₁|hk₁⟩|hx
  · subst t k
    norm_num [alpha,tri] at hD hc' ho
    replace ho := sub_pos.mpr ho
    exact five_each hf hz (e:=f^2/(1-21/10*z))
      (div_mul_cancel₀ _ ho.ne').symm.le hf₂ (by linarith only [hD]) hc
      (by linarith only [hc']) (div_pos (sq_pos_of_pos hf) ho)
  · exact many_sites hf hf₃ hz hk (.inl ⟨hx,hk₁⟩) he hD hc
  · exact many_sites hf hf₃ hz hk (.inr hx) he hD hc

end SteinerMatching
