import AnalyticThickness.Expansion
import AnalyticThickness.Average

/-! A weighted coefficient bound independent of node separation. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory
namespace Newton

variable {h : ℕ} {t : ℕ → ℂ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {ζ : ℝ}

theorem weighted_monomials (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t h)
    (hz : 0 ≤ ζ)
    (hc : ∀ j < h, (∏ i ∈ range j, (ζ + ‖t i‖)) ≤ 2 * ∏ i ∈ range j, ‖t i‖) :
    (∑ n ∈ range h, ‖monomial t (blend t μ) h n‖ * ζ^n) ≤ 4 * h := by
  let p := monomial t (blend t μ) h
  let a : ℕ → ℂ := fun n => direction (p n) * (ζ^n : ℝ)
  have ha (n : ℕ) : ‖a n‖ ≤ 1 * ζ ^ n := by
    dsimp only [a]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg hz _)]
    exact mul_le_mul_of_nonneg_right (direction_le (p n)) (pow_nonneg hz _)
  have g := blend_tail hu ht (by norm_num : (0:ℝ) ≤ 1) ha hc
  have w : applyAt t a (blend t μ) h 0 = ↑(∑ i ∈ range h, ‖p i‖ * ζ^i) := by
    rw [expansion,Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    change p i * (direction (p i) * (ζ^i : ℝ)) = _
    rw [← mul_assoc,direction_eq,Complex.ofReal_mul]
  rw [w,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg (by intros; positivity)),
    mul_one] at g
  exact g

theorem crowded (t : ℕ → ℂ) {ε : ℝ} (he : 0 ≤ ε) (hz : 0 ≤ ζ)
    (hε : ∀ i < h, ζ ≤ ε * ‖t i‖) (fit : (1+ε)^h ≤ 2) {j : ℕ} (hj : j < h) :
    (∏ i ∈ range j, (ζ + ‖t i‖)) ≤ 2 * ∏ i ∈ range j, ‖t i‖ := by
  have e : (1+ε)^j ≤ 2 := le_trans (pow_le_pow_right₀ (by linarith) hj.le) fit
  refine le_trans ?_ (mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ ∏ i ∈ range j, ‖t i‖))
  rw [← card_range j,← prod_const,card_range,← prod_mul_distrib]
  apply prod_le_prod
  · intro _ _
    positivity
  intro i hi
  linarith [hε i (lt_trans (mem_range.mp hi) hj)]

theorem interpolation_bound (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t h)
    (hz : 0 ≤ ζ) {ε : ℝ} (he : 0 ≤ ε)
    (hε : ∀ i < h, ζ ≤ ε * ‖t i‖) (fit : (1+ε)^h ≤ 2) :
    (∑ n ∈ range h, ‖monomial t (blend t μ) h n‖ * ζ^n) ≤ 4 * h :=
  weighted_monomials hu ht hz fun _ hj => crowded t he hz hε fit hj

end Newton
end

end AnalyticThickness
