import RealOverlap.Quantile

/-! An averaged square-root odds estimate including atoms. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

def rootOdds (p : ℝ) := √((1 - p) / p)

lemma rootOdds_nn (p : ℝ) : 0 ≤ rootOdds p := Real.sqrt_nonneg _

private lemma rootOdds_point {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    rootOdds p ≤ √(2 * (1 - p)) + (if p < 1/2 then 1 / √p else 0) := by
  unfold rootOdds
  split
  next hp =>
    refine le_add_of_nonneg_of_le (Real.sqrt_nonneg _) ?_
    rw [Real.sqrt_div (sub_nonneg.mpr h')]
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_one.mpr (by linarith)) (Real.sqrt_nonneg _)
  next hp =>
    rw [add_zero]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ (by linarith : 0 < p)]
    nlinarith

private lemma high_sum (F : Ω → ℝ) (h' : ∀ x, F x ≤ 1) :
    (∑ x, μ.p x * √(2 * (1 - F x))) ≤
      √(2 * ∑ x, μ.p x * (1 - F x)) := by
  calc
    _ = ∑ x, √(μ.p x) * √(μ.p x * (2 * (1 - F x))) := by
      refine sum_congr rfl fun x _ => ?_
      rw [Real.sqrt_mul (μ.nn x), ← mul_assoc, Real.mul_self_sqrt (μ.nn x)]
    _ ≤ √(∑ x, μ.p x) * √(∑ x, μ.p x * (2 * (1 - F x))) :=
      Real.sum_sqrt_mul_sqrt_le _ μ.nn fun x =>
        mul_nonneg (μ.nn x) (mul_nonneg zero_le_two (sub_nonneg.mpr (h' x)))
    _ = _ := by
      rw [μ.total, Real.sqrt_one, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun x _ => by ring

theorem odds_bound (X F : Ω → ℝ)
    (h : ∀ x, μ.mass (univ.filter fun y => X y ≤ X x) ≤ F x)
    (h' : ∀ x, F x ≤ 1) :
    ∑ x, μ.p x * rootOdds (F x) ≤ 3 * √(2 * ∑ x, μ.p x * (1 - F x)) := by
  let E := univ.filter fun x => F x < 1/2
  have he : μ.mass E ≤ 2 * ∑ x, μ.p x * (1 - F x) := by
    rw [mass, show E = _ from rfl, sum_filter, mul_sum]
    refine sum_le_sum fun x _ => ?_
    have ha := μ.nn x
    have hb := h' x
    split <;> nlinarith
  calc
    _ ≤ ∑ x, μ.p x * (√(2 * (1 - F x)) + (if F x < 1/2 then 1 / √(F x) else 0)) :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (rootOdds_point ((μ.mass_nn _).trans (h x)) (h' x)) (μ.nn x)
    _ = (∑ x, μ.p x * √(2 * (1 - F x))) + ∑ x ∈ E, μ.p x / √(F x) := by
      simp only [mul_add, sum_add_distrib, mul_ite, mul_zero, E, sum_filter, mul_one_div]
    _ ≤ √(2 * ∑ x, μ.p x * (1 - F x)) + 2 * √(μ.mass E) :=
      add_le_add (high_sum μ F h') (quantile μ X F h E)
    _ ≤ _ := by linarith [Real.sqrt_le_sqrt he]

end RealOverlap
