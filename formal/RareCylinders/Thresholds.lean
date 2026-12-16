import RareCylinders.Savings

/-! Both recursive branches still lie above the induction threshold. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

theorem restart_threshold {j h T Q C U : ℝ} {D : ℕ} (hh : 0 < h)
    (hj : 2*h ≤ j) (he : 4 ≤ D) (hq : 0 ≤ Q) (hc : 0 ≤ C) (hu : 0 ≤ U)
    (fit : C*j^D*(Q+U*j^2) ≤ T) :
    C*h^D*(Q+U*h^2+U*h^2) ≤ T*(h/j)^2/2 := by
  have hz : 0 < j := by linarith
  have ht : 0 ≤ T := le_trans (by positivity) fit
  have hi : C*(Q+U*j^2) ≤ T/j^D := by
    rw [le_div_iff₀ (by positivity : 0 < j^D)]
    linarith only [fit]
  have hy : U*h^2 ≤ U*j^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hh.le (by linarith) _) hu
  have ha : C*(Q+U*h^2+U*h^2) ≤ 2*(T/j^D) := by
    linarith only [mul_le_mul_of_nonneg_left hy hc, hi, mul_nonneg hc hq]
  have hl := (le_div_iff₀ (by positivity : 0 < h^D)).mp
    (ha.trans (lower_order_gain hh hj he ht))
  linarith only [hl]

/-- The increment can include the logarithmic charge for rescaling a derivative. -/
theorem derivative_threshold {j C T Q U K inc : ℝ} {D : ℕ} (hj : 1 < j)
    (hc : 0 ≤ C) (hs : 2*C ≤ j) (hd : 2*C+2 ≤ (D:ℝ))
    (hq : 0 ≤ Q) (hu : 0 ≤ U) (hk : 0 ≤ K) (hi : inc ≤ U*j)
    (fit : K*j^D*(Q+U*j^2) ≤ T) :
    K*(j-1)^D*(Q+inc+U*(j-1)^2) ≤ (1-C/j)*T := by
  have hz : 0 < j := by linarith
  have hz' : 0 < j-1 := by linarith
  have ht : 0 ≤ T := le_trans (by positivity) fit
  have hl : K*(Q+inc+U*(j-1)^2) ≤ T/j^D := by
    have h : Q+inc+U*(j-1)^2 ≤ Q+U*j^2 := by
      linarith only [hi, mul_le_mul_of_nonneg_left hj.le hu]
    refine le_trans (mul_le_mul_of_nonneg_left h hk) ?_
    rw [le_div_iff₀ (by positivity : 0 < j^D)]
    linarith only [fit]
  have hy : T/j^D ≤ (1+1/j)*(T/j^D) := by
    exact le_mul_of_one_le_left (by positivity) (by simp [hz.le])
  have he := (le_div_iff₀ (by positivity : 0 < (j-1)^D)).mp
    (hl.trans (hy.trans (derivative_gain hj hc hs hd ht)))
  linarith only [he]

end RareCylinders
