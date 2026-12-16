import RareCylinders.Schedule

/-! Precision retained by each of the two restart mechanisms. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- Taking one derivative pays its time penalty and leaves a union margin. -/
theorem derivative_gain {j C T : ℝ} {P : ℕ} (hj : 1 < j) (_hc : 0 ≤ C)
    (hs : 2*C ≤ j) (hp : 2*C+2 ≤ (P:ℝ)) (ht : 0 ≤ T) :
    (1+1/j) * (T/j^P) ≤ (1-C/j)*T/(j-1)^P := by
  have hz : 0 < j := by linarith
  have hz' : 0 < j-1 := by linarith
  have hv : 0 ≤ 1-C/j := by
    exact sub_nonneg.mpr ((div_le_one hz).mpr (by linarith))
  have hi : 1+(P:ℝ)/j ≤ (j/(j-1))^P := by
    have l : 1+1/j ≤ j/(j-1) := by field_simp; linarith
    calc
      _ = 1+(P:ℝ)*(1/j) := by ring
      _ ≤ (1+1/j)^P := one_add_mul_le_pow (by linarith [show 0 < 1/j by positivity]) _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) l _
  have hd : 1+1/j ≤ (1-C/j)*(1+(P:ℝ)/j) := by
    have u : 1/2 ≤ 1-C/j := by field_simp; linarith
    have v : C+1 ≤ (1-C/j)*(P:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right u (show (0:ℝ) ≤ P by positivity)]
    calc
      _ = 1-C/j+(C+1)/j := by ring
      _ ≤ 1-C/j+((1-C/j)*(P:ℝ))/j := by
        exact add_le_add_right (div_le_div_of_nonneg_right v hz.le) _
      _ = _ := by ring
  have q := hd.trans (mul_le_mul_of_nonneg_left hi hv)
  rw [div_pow] at q
  calc
    _ ≤ (1-C/j)*(j^P/(j-1)^P) * (T/j^P) := mul_le_mul_of_nonneg_right q (by positivity)
    _ = _ := by field_simp

/-- A restart at any order up to half the old one at least doubles the rate. -/
theorem lower_order_gain {j h T : ℝ} {P : ℕ} (hh : 0 < h)
    (hj : 2*h ≤ j) (hp : 4 ≤ P) (ht : 0 ≤ T) :
    2 * (T/j^P) ≤ (T*(h/j)^2/2)/h^P := by
  have hz : 0 < j := by linarith
  have hl : 2 ≤ j/h := (le_div_iff₀ hh).mpr hj
  have hk : 4 * (j/h)^2 ≤ (j/h)^P := by
    calc
      _ ≤ (j/h)^2 * (j/h)^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = (j/h)^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) hp
  have aq : 2 ≤ (h/j)^2/2 * (j/h)^P := by
    calc
      _ = (h/j)^2/2 * (4*(j/h)^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk (by positivity)
  calc
    _ ≤ (h/j)^2/2*(j/h)^P*(T/j^P) := mul_le_mul_of_nonneg_right aq (by positivity)
    _ = _ := by rw [div_pow _ _ P]; field_simp

end RareCylinders
