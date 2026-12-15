import PadicOverlap.Cell

/-! Elementary square-root majorant for a logarithmic information cost. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

lemma sqrt_plus (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have : 0 ≤ 2 * Real.sqrt a * Real.sqrt b := by positivity
  linarith

lemma sqrt_sum {J : Type*} (u : Finset J) (f : J → ℝ) (hf : ∀ j, 0 ≤ f j) :
    Real.sqrt (∑ j ∈ u, f j) ≤ ∑ j ∈ u, Real.sqrt (f j) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (sqrt_plus _ _ (hf i) (sum_nonneg fun j _ => hf j)).trans (by linarith)

lemma log_ratio_sum {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {J : Type*} [Fintype J] (f : J → ℝ) (hf : ∀ j, 0 ≤ f j)
    (h : a ≤ b + ∑ j, f j) :
    Real.log (a / b) ≤ 2 * ∑ j, Real.sqrt (f j / b) := by
  have hc : 0 ≤ ∑ j, f j / b := sum_nonneg fun j _ => div_nonneg (hf j) hb.le
  have hg : a / b ≤ 1 + ∑ j, f j / b := by
    calc
      _ ≤ (b + ∑ j, f j) / b := div_le_div_of_nonneg_right h hb.le
      _ = _ := by rw [add_div, div_self hb.ne']; simp only [div_eq_mul_inv, sum_mul]
  have h1 := Real.sqrt_le_sqrt hg
  have h2 := sqrt_plus 1 _ zero_le_one hc
  have h3 := sqrt_sum univ (fun j => f j / b) (fun j => div_nonneg (hf j) hb.le)
  have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos ha hb))
  rw [Real.log_sqrt (div_pos ha hb).le] at h4
  rw [Real.sqrt_one] at h2
  linarith

end PadicOverlap
