import Staircase.Stairs

/-! The staircase is constant on each specified shelf, yet its successive heights differ exponentially. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

open MeasureTheory
noncomputable section

lemma stair_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ stair x :=
  intervalIntegral.integral_nonneg_of_forall hx vpos

lemma stair_upper {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    stair x ≤ y^2 := by
  calc
    stair x ≤ ∫ _ in (0:ℝ)..x, y := by
      refine intervalIntegral.integral_mono_on hx
        (vcont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) ?_
      intro z hz
      exact (vsmall hz.1).trans (hz.2.trans hy)
    _ = x*y := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    _ ≤ y^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hy (hx.trans hy)

lemma stair_lower (n : ℕ) {x : ℝ} (hl : r^n/2 ≤ x) : (r^n)^2/64 ≤ stair x := by
  have hp := pow_pos r_pos n
  have h : r^n/4 ≤ 3*r^n/8 := by linarith
  calc
    (r^n)^2/64 = ∫ _ in r^n/4..(3*r^n/8), r^n/8 := by
      rw [intervalIntegral.integral_const,smul_eq_mul];ring
    _ ≤ ∫ z in r^n/4..(3*r^n/8), vel z := by
      exact intervalIntegral.integral_mono_on h
        (continuous_const.intervalIntegrable _ _) (vcont.intervalIntegrable _ _)
        (fun z hz => vlarge n hz.1 hz.2)
    _ ≤ stair x := by
      exact intervalIntegral.integral_mono_interval (by linarith) h (by linarith)
        (Filter.Eventually.of_forall vpos) (vcont.intervalIntegrable _ _)

lemma stair_eq (n : ℕ) {x : ℝ} (hl : r^n/2 ≤ x) (hu : x ≤ r^n) :
    stair x = stair (r^n) := by
  have h : (∫ y in x..r^n, vel y) = ∫ _ in x..r^n, (0:ℝ) := by
    refine intervalIntegral.integral_congr ?_
    rw [Set.uIcc_of_le hu]
    exact fun y hy => vzero (Or.inr (Or.inr ⟨n, hl.trans hy.1,hy.2⟩))
  rw [intervalIntegral.integral_const,smul_zero] at h
  have e := intervalIntegral.integral_add_adjacent_intervals
    (vcont.intervalIntegrable (μ:=volume) 0 x) (vcont.intervalIntegrable x (r^n))
  rw [h, add_zero] at e
  exact e
end

end Staircase
