import AnalyticThickness.HalfPlane

/-! The action of a Newton interpolant on a weighted remainder sequence. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

namespace Newton

/-- Evaluation of the $j$th Newton basis polynomial in the shift. -/
def diff (t a : ℕ → ℂ) : ℕ → ℕ → ℂ
 | 0, n => a n
 | j+1, n => diff t a j (n+1) - t j * diff t a j n

def applyAt (t a d : ℕ → ℂ) (h n : ℕ) := ∑ j ∈ range h, d j * diff t a j n

variable {t a : ℕ → ℂ} {ζ C : ℝ}

theorem diff_le (ha : ∀ n, ‖a n‖ ≤ C * ζ ^ n) (j n : ℕ) :
    ‖diff t a j n‖ ≤ C * ζ ^ n * ∏ i ∈ range j, (ζ + ‖t i‖) := by
  induction j generalizing n with
  | zero => simpa only [diff,prod_range_zero,mul_one] using ha n
  | succ j ih =>
    rw [diff,prod_range_succ]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (ih (n+1)) (mul_le_mul_of_nonneg_left (ih n) (norm_nonneg _))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem weighted_bound {h : ℕ} (d : ℕ → ℂ)
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C * ζ ^ n)
    (hd : ∀ j < h, ‖d j‖ * ∏ i ∈ range j, ‖t i‖ ≤ 2)
    (hc : ∀ j < h, (∏ i ∈ range j, (ζ + ‖t i‖)) ≤ 2 * ∏ i ∈ range j, ‖t i‖) :
    ‖applyAt t a d h 0‖ ≤ 4 * C * h := by
  unfold applyAt
  refine (norm_sum_le _ _).trans ?_
  have sum : (∑ j ∈ range h, ‖d j * diff t a j 0‖) ≤ ∑ _j ∈ range h, 4*C := by
    apply sum_le_sum
    intro j hj
    have g := mem_range.mp hj
    have p := diff_le (t := t) ha j 0
    rw [pow_zero,mul_one] at p
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (p.trans
      (mul_le_mul_of_nonneg_left (hc j g) hC)) (norm_nonneg (d j))).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hd j g) hC]
  exact sum.trans (by rw [sum_const,card_range,nsmul_eq_mul,mul_comm])

theorem resolvent_bound {h : ℕ} {u : ℝ} (hu : 0 ≤ u) (good : Good t h)
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C * ζ ^ n)
    (hc : ∀ j < h, (∏ i ∈ range j, (ζ + ‖t i‖)) ≤ 2 * ∏ i ∈ range j, ‖t i‖) :
    ‖applyAt t a (coef t u) h 0‖ ≤ 4 * C * h := by
  apply weighted_bound _ hC ha _ hc
  exact fun _j hj => coefficient hu (fun i hi => good i (by omega))

end Newton
end

end AnalyticThickness
