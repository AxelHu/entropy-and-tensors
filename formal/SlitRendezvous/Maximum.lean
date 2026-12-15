import SlitRendezvous.Split

/-! Strict sign everywhere except at the required inner zero. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}


lemma max_left (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hg : Rising g c) (ha : amoment g b c = 0)
    (hs : 0 ≤ s) (hsb : s < b) :
    (∫ t in (0:ℝ)..b, crest (t-s)*g t) < 0 := by
  have hn := rising_negative hb hbc hc hg ha
  have hh : ∀ t ∈ Icc 0 b, g t < 0 := fun t ht =>
    (hg.strict.monotoneOn (show t ∈ Icc 0 c from ⟨ht.1,ht.2.trans hbc.le⟩)
      (show b ∈ Icc 0 c from ⟨hb.le,hbc.le⟩) ht.2).trans_lt hn
  refine lt_of_lt_of_eq ?_ (intervalIntegral.integral_zero (μ:=volume) (a:=0) (b:=b) (E:=ℝ))
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hb (by have := hg.cont;fun_prop) continuousOn_const ?_ ?_
  · intro t ht
    have hn' := hh t (Ioc_subset_Icc_self ht)
    exact mul_nonpos_of_nonneg_of_nonpos (wave_nn (le_max_right _ _) (max_lt
      (by linarith [ht.2]) (by linarith))) hn'.le
  · refine ⟨b,right_mem_Icc.mpr hb.le,?_⟩
    dsimp only
    rw [crest_up (by linarith : 0 ≤ b-s)]
    exact mul_neg_of_pos_of_neg (wave_pos (by linarith) (by linarith)) hn

lemma max_right (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hg : Rising g c) (ha : amoment g b c = 0)
    (hbs : b < s) (hsc : s < c) :
    (∫ t in b..c, crest (s-t)*g t) < 0 := by
  obtain ⟨u,hu,he⟩ := rising_zero hb hbc hc hg ha
  have hub := hu.1
  have huc := hu.2
  have ht := wave_pos (a:=c-u) (by linarith) (by linarith)
  have hn := rising_negative hb hbc hc hg ha
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f:=fun t => wave (c-u) * (crest (s-t) * g t)) (g:=fun t => crest (s-u) * (wave (c-t) * g t))
    hbc (by have := hg.cont;fun_prop) (by have := hg.cont;fun_prop)
    (by
      intro t hv
      simp only [← mul_assoc]
      exact max_det hb hc hg hu he hsc t (Ioc_subset_Icc_self hv))
    (by
      refine ⟨b,left_mem_Icc.mpr hbc.le,?_⟩
      simp only [← mul_assoc]
      rw [mul_comm (wave (c-u))]
      apply mul_lt_mul_of_neg_right _ hn
      have hw := crest_rise (s:=c-s) (t:=c-u) (u:=c-b) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
      rwa [show c-u-(c-s)=s-u by ring,show c-b-(c-s)=s-b by ring] at hw)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hlt
  unfold amoment at ha
  rw [ha,mul_zero] at hlt
  exact neg_of_mul_neg_right hlt ht.le

theorem back_max_zero (hb : 0 < b) (hbc : b < c)
    (hg : Rising g c) (ha : amoment g b c = 0)
    (hj : jmoment g b c = p) : back g c c p b = 0 := by
  rw [contact_split hg.cont ha hj hbc.le,past_zero hb.le le_rfl,future_zero le_rfl hbc.le,
    add_zero]

theorem back_max_neg (hb : 0 < b) (hbc : b < c) (hc : c < π)
    (hg : Rising g c) (ha : amoment g b c = 0)
    (hj : jmoment g b c = p) (hs : 0 ≤ s) (hsc : s < c) (hn : s ≠ b) :
    back g c c p s < 0 := by
  rw [contact_split hg.cont ha hj hsc.le]
  rcases hn.lt_or_gt with h|h
  · rw [future_zero h.le hbc.le,add_zero]
    exact max_left hb hbc hc hg ha hs h
  rw [past_zero hb.le h.le,zero_add]
  exact max_right hb hbc hc hg ha h hsc
