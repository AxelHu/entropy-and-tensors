import SlitRendezvous.Maximum

/-! Opposite face signs from deliberately rounded outward table bounds. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace SlitRendezvous
set_option maxHeartbeats 1200000
variable {a b c t u s d p q : ℝ} {g f : ℝ → ℝ}


def eqI (A J T R : ℝ) := A - J / (1+R) * T
def eqII (H V q b : ℝ) := (1-q/4)*H - q*V - q*wave b

variable {A J T R H V : ℝ}

lemma first_face_neg (ha : 10^10*A ≤ 3.4008)
    (hj : 8.7991 ≤ 10^6*J) (ht : 4.5465 ≤ 10^5*T)
    (hr : -1 < R) (hr' : R ≤ 0.17509) :
    eqI A J T R < 0 := by
  have hd : 0 < 1+R := by linarith
  have hp : 7488/10^9 ≤ J / (1+R) := (le_div_iff₀ hd).mpr (by linarith)
  unfold eqI
  linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ T by linarith)]

lemma first_face_pos (ha : 3.4174 ≤ 10^10*A)
    (hj : 10^6*J ≤ 8.8121) (ht : 10^5*T ≤ 4.5491)
    (ht' : 0 ≤ T) (hr : 0.17506 ≤ R) :
    0 < eqI A J T R := by
  have hd : 0 < 1+R := by linarith
  have hp : J / (1+R) ≤ 750/10^8 := (div_le_iff₀ hd).mpr (by linarith)
  unfold eqI
  linarith [mul_le_mul_of_nonneg_right hp ht']

lemma second_face_pos (hu : 3 ≤ 10^9*H) (hv : V ≤ 0.21*b)
    (hq : 1.78 ≤ q) (hq' : q ≤ 1.81) (he : b = 1/10^10) :
    0 < eqII H V q b := by
  have hs : V + wave b ≤ 0.71*b := by
    unfold wave
    linarith [sin_le (x:=b/2) (by linarith)]
  subst b
  unfold eqII
  linarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ H by linarith),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ q by linarith)]

lemma second_face_neg (hu : 10^9*H ≤ 3.5) (hv : -0.001*b ≤ V)
    (hq : 1.78 ≤ q) (hq' : q ≤ 1.81) (he : b = 5/10^9) :
    eqII H V q b < 0 := by
  have hs : 0.374*b ≤ V + wave b := by
    unfold wave
    have h₁ := Real.sin_gt_sub_cube (show 0 < b/2 by linarith) (by linarith)
    subst b
    linarith
  subst b
  unfold eqII
  linarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-q/4 by linarith),
    mul_le_mul_of_nonneg_left hs (show 0 ≤ q by linarith)]
