import SecondTransition.Stability

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma peak_le_time (hh : 2 ≤ h) (hβ : 0 ≤ β) (hz : 0 ≤ x) :
    profit h β x ≤ β := by
  have ht := bow_lower (show 1 ≤ h by omega) hz
  unfold bow at ht
  have hz' : ((h+1)-h*x)*x^h-x ≤ 1 := by linarith [sq_nonneg (1-x)]
  unfold profit
  exact (sub_le_self _ (by positivity)).trans (mul_le_of_le_one_right hβ hz')

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {i j : ℕ} {z : ℝ}

lemma anchor_sq (hh : 2 ≤ h) (T : Peak h P.time z)
    (hj : j ∈ I) (ht : P.optimal h j) :
    profit h P.time z*(P.w j-z)^2 ≤ 3*P.gap h z := by
  have ha := P.anchor_loss hh T hj ht
  unfold gap
  linarith only [ha,mul_nonneg T.winning.le (sub_nonneg.mpr (P.capped j))]

lemma fresh_loss (hh : 2 ≤ h) (T : Peak h P.time z)
    (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    profit h P.time z*P.freshLoss z i ≤ 6*P.pointGap h z j i := by
  have hn := P.gap_nonneg hh T
  have hp := P.sandwich hi hj ht
  have hs := mul_le_mul_of_nonneg_left (P.subloss hh hi hj ht).2.2 P.time_nonneg
  have hv := mul_nonneg P.time_nonneg hp
  have hd := P.d0 i hi
  have hu := (P.bounded hi).1
  unfold freshLoss pointGap
  unfold newLoss at hs
  by_cases hij : i < j
  · rw [if_pos hij] at hs
    have h₁ := P.order i hi j hj hij
    have h₂ : P.w i-P.w j ≤ 1 := by linarith only [P.w1 hi,P.w0 j hj]
    have h₃ := sub_nonneg.mpr h₁
    have h₄ : (P.w i-z)^2 ≤ 2*(P.w i-P.w j)+2*(P.w j-z)^2 := by
      have h5 := sq_pair (P.w i-P.w j) (P.w j-z)
      rw [sub_add_sub_cancel] at h5
      linarith only [h5,mul_le_of_le_one_right h₃ h₂]
    have h₅ := mul_le_mul_of_nonneg_left h₄ (mul_nonneg T.winning.le hd)
    have h₆ := mul_le_mul_of_nonneg_right (peak_le_time hh P.time_nonneg T.pos.le) (mul_nonneg hd h₃)
    have h₇ := (mul_le_of_le_one_right (mul_nonneg T.winning.le (sq_nonneg _)) hu).trans
      (P.anchor_sq hh T hj ht)
    linarith only [h₅,h₆,h₇,hs,hv]
  rw [if_neg hij] at hs
  have h₀ := mul_le_mul_of_nonneg_right (P.revenue_le ht) hd
  have h₁ := mul_le_of_le_one_right hn hu
  have h₂ := mul_le_of_le_one_right (mul_nonneg T.winning.le hd)
    (interval_sq (P.w0 i hi) (P.w1 hi) T.pos.le T.one.le)
  unfold gap at *
  linarith only [h₀,h₁,h₂,hs,hv,hn]

lemma displacement_loss (hh : 2 ≤ h) (T : Peak h P.time z)
    (hi : i ∈ I) (hj : j ∈ I) (ht : P.optimal h j) :
    (profit h P.time z)^2*P.displaced z i ≤ 10*P.time*P.pointGap h z j i := by
  have h₀ := T.winning.le
  have h₁ := P.time_nonneg
  have h₂ := P.gap_nonneg hh T
  have h₃ := P.sandwich hi hj ht
  have h₄ := interval_sq (P.w0 i hi) (P.w1 hi) T.pos.le T.one.le
  have hd := mul_nonneg (P.e0 i hi) (sub_nonneg.mpr (P.capped i))
  have hs : profit h P.time z * ((P.e i+P.d i)*(P.w i-z)^2) ≤ 9*P.pointGap h z j i := by
    have he := P.reuse_loss hh T hi hj ht
    have hu := P.fresh_loss hh T hi hj ht
    unfold reuseLoss at he
    unfold freshLoss at hu
    linarith only [he,hu,mul_nonneg h₀ hd]
  have hv : profit h P.time z*(P.w i-z)^2 ≤
      P.pointGap h z j i + P.time*((P.e i+P.d i)*(P.w i-z)^2) := by
    have he := mul_le_mul_of_nonneg_left
      (P.residual (R := P.yieldAt 1 h j) hh hi hj) h₁
    have hu := P.revenue_le ht
    have hb := mul_le_mul_of_nonneg_right (hu.trans he) (sq_nonneg (P.w i-z))
    have hx := mul_le_of_le_one_right h₂ h₄
    have hy := mul_le_of_le_one_right (mul_nonneg h₁ h₃) h₄
    unfold pointGap gap at *
    linarith only [hb,hx,hy]
  have hm : 0 ≤ P.pointGap h z j i := add_nonneg h₂ (mul_nonneg h₁ h₃)
  unfold displaced
  linarith only [mul_le_mul_of_nonneg_left hv h₀,mul_le_mul_of_nonneg_left hs h₁,
    mul_le_mul_of_nonneg_right (peak_le_time hh h₁ T.pos.le) hm]

end Profile


end SecondTransition
end
