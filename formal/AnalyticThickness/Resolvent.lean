import AnalyticThickness.WeightedTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Newton's exact resolvent identity in the forward shift. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section
namespace Newton

variable {t : ℕ → ℂ} {u : ℝ}

theorem nz (hu : 0 ≤ u) (w : ℂ) (hw : 0 < w.re) : (u:ℂ)+w ≠ 0 :=
  norm_pos_iff.mp (hu.trans_lt (norm_re hu hw))

def err (t : ℕ → ℂ) (u : ℝ) (j : ℕ) : ℂ :=
  (-1:ℂ)^(j+1) * (1+u)*u / (∏ i ∈ range (j+1), ((u:ℂ)+t i))

theorem adjacent {j : ℕ} (hu : 0 ≤ u) (ht : Good t (j+2)) :
    coef t u (j+1) * ((u:ℂ)+t (j+1)) = -err t u j := by
  have nh := nz hu _ (ht (j+1) (by omega)).1
  rw [coef, err, prod_range_succ (n := j+1),pow_succ,div_mul_eq_div_div,
    div_mul_cancel₀ _ nh]
  ring

theorem shift (a : ℕ → ℂ) (n : ℕ) (hu : 0 ≤ u) {j : ℕ} (ht : Good t (j+1)) :
    (u:ℂ)*applyAt t a (coef t u) (j+1) n + applyAt t a (coef t u) (j+1) (n+1)
      = (1+u)*a (n+1) + err t u j * diff t a (j+1) n := by
  induction j with
  | zero =>
    have nz0 := nz hu _ (ht 0 (by omega)).1
    unfold applyAt err
    rw [sum_range_succ,sum_range_succ,prod_range_succ]
    simp only [sum_range_zero,prod_range_zero,zero_add,one_mul,coef,diff]
    field_simp
    ring
  | succ j ih =>
    have g := ih (fun i hi => ht i (by omega))
    have eq : err t u (j+1) = coef t u (j+1) := by
      rw [err, coef, pow_succ _ (j+1),pow_succ _ j]
      ring
    have q := adjacent hu ht
    unfold applyAt
    have df : diff t a (j+2) n = diff t a (j+1) (n+1) - t (j+1)*diff t a (j+1) n := rfl
    rw [sum_range_succ _ (j+1),sum_range_succ _ (j+1),df,eq]
    unfold applyAt at g
    linear_combination g + diff t a (j+1) n * q

theorem exact_action {j : ℕ} (a : ℕ → ℂ) (n : ℕ) (hu : 0 ≤ u)
    (ht : Good t (j+1)) (ha : diff t a (j+1) n = 0) :
    (u:ℂ)*applyAt t a (coef t u) (j+1) n + applyAt t a (coef t u) (j+1) (n+1)
      = (1+u)*a (n+1) := by
  rw [shift a n hu ht, ha, mul_zero, add_zero]

end Newton
end

end AnalyticThickness
