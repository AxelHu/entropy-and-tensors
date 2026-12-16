import AnalyticThickness.Resolvent
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Positive mixtures of Newton resolvents on the right half-plane. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section
open MeasureTheory
namespace Newton

variable {h : ℕ} {t a : ℕ → ℂ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {ζ C : ℝ}

def blend (t : ℕ → ℂ) (μ : Measure ℝ) (j : ℕ) := ∫ u, coef t u j ∂μ

theorem good_pos {j : ℕ} (ht : Good t (j+1)) :
    0 < ∏ i ∈ range j, ‖t i‖ :=
  prod_pos fun i hi => (ht i (lt_trans (mem_range.mp hi) (Nat.lt_succ_self _))).1.trans_le
    (Complex.re_le_norm (t i))

omit [IsProbabilityMeasure μ] in
theorem coef_ae {j : ℕ} (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t (j+1)) :
    ∀ᵐ u ∂μ, ‖coef t u j‖ ≤ 2 / ∏ i ∈ range j, ‖t i‖ :=
  hu.mono fun _u hu' => (le_div_iff₀ (good_pos ht)).mpr (coefficient hu' ht)

theorem coef_integrable {j : ℕ} (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t (j+1)) :
    Integrable (fun u => coef t u j) μ := by
  apply Integrable.of_bound _ _ (coef_ae hu ht)
  apply Measurable.aestronglyMeasurable
  cases j with
  | zero => simp only [coef]; fun_prop
  | succ j => simp only [coef]; fun_prop

theorem blend_bound {j : ℕ} (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t (j+1)) :
    ‖blend t μ j‖ * (∏ i ∈ range j, ‖t i‖) ≤ 2 := by
  apply (le_div_iff₀ (good_pos ht)).mp
  have p := norm_integral_le_of_norm_le_const (coef_ae hu ht)
  simpa [blend] using p

theorem blend_tail (hu : ∀ᵐ u ∂μ, 0 ≤ u) (ht : Good t h)
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C * ζ ^ n)
    (hc : ∀ j < h, (∏ i ∈ range j, (ζ + ‖t i‖)) ≤ 2 * ∏ i ∈ range j, ‖t i‖) :
    ‖applyAt t a (blend t μ) h 0‖ ≤ 4 * C * h := by
  apply weighted_bound _ hC ha _ hc
  exact fun _j hj => blend_bound hu (fun i hi => ht i (by omega))

end Newton
end

end AnalyticThickness
