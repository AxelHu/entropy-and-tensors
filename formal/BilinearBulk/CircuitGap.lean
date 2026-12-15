import BilinearTails.WidthTwo

noncomputable section
namespace BilinearBulk

variable {ρ u v W H D e r p α a b k c : ℝ}



def short (a p k : ℝ) : ℝ := 4*(2*a-1) + 4*p*(1-a) + k*(p-4)

def feeCurve (a p k b : ℝ) : ℝ :=
  8*p*(2*a-1)*b + 4*p*k*(1-a) + k^2*(p-4) - p*(max 0 (k-2*(a+1)))^2

theorem arc (h : 0 < p) (ha : 1 ≤ a) (hp : p < a^2+2) (hk : k ≤ p) :
    k*short a p k - p*(k-2*(a+1))^2 < 0 := by
  unfold short
  have hx := mul_pos h (sub_pos.mpr hp)
  have hy := mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ p-k+2*a-1 from by linarith)
  linarith only [hx,hy]

theorem circuit_gap (ha : 2 < a) (hg : 4 < p) (hp : p < a^2+2)
    (hk : 0 < k) (hu : k ≤ p) (hb : 2*p*b ≤ k) :
    feeCurve a p k b < 0 := by
  have hp' : 0 < p := by linarith
  have h : feeCurve a p k b ≤ k*short a p k - p*(max 0 (k-2*(a+1)))^2 := by
    unfold short feeCurve
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*a-1 by linarith)]
  apply lt_of_le_of_lt h
  rcases le_or_gt (2*(a+1)) k with he|he
  · rw [max_eq_right (sub_nonneg.mpr he)]
    exact arc hp' (by linarith) hp hu
  rw [max_eq_left (by linarith),zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero]
  apply mul_neg_of_pos_of_neg hk
  rcases le_or_gt p (2*(a+1)) with hu'|hu'
  · unfold short
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hg.le),
      mul_neg_of_pos_of_neg (show 0 < p-2 by linarith) (show p-4*a+2 < 0 by linarith)]
  have hx := arc (a:=a) (p:=p) (k:=2*(a+1)) hp' (by linarith) hp hu'.le
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero] at hx
  have hy := neg_of_mul_neg_right hx (by linarith)
  unfold short at *
  nlinarith only [hy,mul_pos (sub_pos.mpr he) (sub_pos.mpr hg)]

lemma four_gap (hk : 0 < k) (hu : k ≤ 6) (hb : 12*b ≤ k) (hs : 8*b ≤ 3) :
    feeCurve 2 6 k b < 0 := by
  unfold feeCurve
  rw [max_eq_left (by linarith)]
  rcases hu.eq_or_lt with h|h
  · subst k; linarith
  nlinarith only [hb,mul_neg_of_pos_of_neg hk (sub_neg.mpr h)]

lemma five_gap (hk : 0 < k) (hu : k ≤ 5) (hb : 10*b ≤ k) (hs : 8*b ≤ 1) :
    feeCurve (3/2) 5 k b < 0 := by
  unfold feeCurve
  rw [max_eq_left (by linarith)]
  rcases le_or_gt k (5/4) with h|h
  · nlinarith only [hb,hk,mul_le_mul_of_nonneg_left h hk.le]
  nlinarith only [hs,mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr hu),h]

end BilinearBulk
