import SlitRendezvous.MomentSigns

/-! Unwinding the two endpoint moment constraints. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}


lemma dual_wave (c s t : ℝ) : wave (t-s) =
    wave (c-s) * cos ((c-t)/2) - cos ((c-s)/2) * wave (c-t) := by
  unfold wave
  rw [show (t-s)/2=(c-s)/2-(c-t)/2 by ring, sin_sub]

lemma contact_moment (hg : Continuous g) (ha : amoment g b c = 0)
    (hj : jmoment g b c = p) :
    (∫ t in b..c, wave (t-s)*g t) = wave (c-s) * p := by
  have h : (∫ t in b..c, wave (t-s)*g t) =
       ∫ t in b..c, wave (c-s)*(cos ((c-t)/2)*g t) - cos ((c-s)/2)*(wave (c-t)*g t) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [dual_wave c s t,sub_mul,mul_assoc,mul_assoc]
  rw [h,intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  · unfold amoment at ha
    unfold jmoment at hj
    rw [ha,hj,mul_zero,sub_zero]
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma crest_minus (x : ℝ) : crest x = wave x + crest (-x) := by
  rcases le_total 0 x with h|h
  · rw [crest_up h,crest_flat (by linarith : -x ≤ 0),add_zero]
  rw [crest_flat h,crest_up (by linarith : 0 ≤ -x)]
  simp [wave,neg_div]

lemma contact_split (hg : Continuous g) (ha : amoment g b c = 0)
    (hj : jmoment g b c = p) (hs : s ≤ c) :
    back g c c p s =
      (∫ t in (0:ℝ)..b, crest (t-s)*g t) + ∫ t in b..c, crest (s-t)*g t := by
  have h : (∫ t in b..c, crest (t-s)*g t) =
      ∫ t in b..c, wave (t-s)*g t + crest (s-t)*g t := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [crest_minus (t-s),neg_sub,add_mul]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), contact_moment hg ha hj] at h
  unfold back
  have h₁ : Continuous (fun t => crest (t-s)*g t) := by fun_prop
  rw [crest_up (sub_nonneg.mpr hs),
    ←intervalIntegral.integral_add_adjacent_intervals (h₁.intervalIntegrable 0 b)
    (h₁.intervalIntegrable b c),h]
  ring

lemma past_zero (hg : 0 ≤ b) (h : b ≤ s) :
    (∫ t in (0:ℝ)..b, crest (t-s)*g t) = 0 := by
  refine Eq.trans ?_ (intervalIntegral.integral_zero (μ:=volume) (a:=0) (b:=b) (E:=ℝ))
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hg] at ht
  dsimp only
  rw [crest_flat (sub_nonpos.mpr <| ht.2.trans h),zero_mul]

lemma future_zero (h : s ≤ b) (hbc : b ≤ c) :
    (∫ t in b..c, crest (s-t)*g t) = 0 := by
  rw [← intervalIntegral.integral_zero (μ:=volume) (a:=b) (b:=c) (E:=ℝ)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hbc] at ht
  dsimp only
  rw [crest_flat (sub_nonpos.mpr <| h.trans ht.1),zero_mul]
