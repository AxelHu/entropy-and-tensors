import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Stable Newton coefficients for a normalized resolvent kernel, including repeated nodes. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

namespace Newton

def coef (t : ℕ → ℂ) (u : ℝ) : ℕ → ℂ
  | 0 => ((1:ℂ)+u)*t 0/((u:ℂ)+t 0)
  | j+1 => (-1:ℂ)^j * (1+u)*u / (∏ i ∈ range (j+2), ((u:ℂ)+t i))

def Good (t : ℕ → ℂ) (h : ℕ) := ∀ i < h, 0 < (t i).re ∧ ‖t i‖ ≤ 1

variable {u : ℝ} {w : ℂ}

theorem norm_re (_hu : 0 ≤ u) (hr : 0 < w.re) : u < ‖(u:ℂ)+w‖ := by
  have p := Complex.re_le_norm ((u:ℂ)+w)
  rw [Complex.add_re,Complex.ofReal_re] at p
  linarith

theorem norm_shift (hu : 0 ≤ u) (hr : 0 < w.re) :
    ‖w‖ ≤ ‖(u:ℂ)+w‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply, Complex.add_re,
    Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,zero_add]
  nlinarith

theorem head_le (hu : 0 ≤ u) (hr : 0 < w.re) (hm : ‖w‖ ≤ 1) :
    (1+u)*‖w‖ ≤ 2*‖(u:ℂ)+w‖ := by
  linarith [norm_shift hu hr,norm_re hu hr,mul_le_mul_of_nonneg_left hm hu]

theorem prod_le {t : ℕ → ℂ} {n : ℕ} (hu : 0 ≤ u) (h : Good t (n+1)) :
    (1+u)*(∏ i ∈ range (n+1), ‖t i‖) ≤ 2*(∏ i ∈ range (n+1), ‖(u:ℂ)+t i‖) := by
  induction n with
  | zero =>
    simpa using head_le hu (h 0 (by omega)).1 (h 0 (by omega)).2
  | succ n ih =>
    rw [prod_range_succ,prod_range_succ (fun i => ‖(u:ℂ)+t i‖),← mul_assoc,← mul_assoc]
    have p := ih (fun i hi => h i (by omega))
    exact mul_le_mul p (norm_shift hu (h (n+1) (by omega)).1) (norm_nonneg _) (by positivity)

theorem coefficient {t : ℕ → ℂ} {j : ℕ} (hu : 0 ≤ u) (h : Good t (j+1)) :
    ‖coef t u j‖ * (∏ i ∈ range j, ‖t i‖) ≤ 2 := by
  have normu : ‖(1:ℂ)+u‖ = 1+u := by
    rw [← Complex.ofReal_one,← Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  cases j with
  | zero =>
    rw [coef, norm_div,norm_mul,normu,prod_range_zero,mul_one]
    exact (div_le_iff₀ (hu.trans_lt (norm_re hu (h 0 (by omega)).1))).mpr
      (head_le hu (h 0 (by omega)).1 (h 0 (by omega)).2)
  | succ j =>
    have pp : 0 < ∏ i ∈ range (j+2), ‖(u:ℂ)+t i‖ :=
      prod_pos (fun i hi => hu.trans_lt (norm_re hu (h i (mem_range.mp hi)).1))
    simp only [coef,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      normu,Complex.norm_real,Real.norm_of_nonneg hu,norm_prod]
    rw [div_mul_eq_mul_div,div_le_iff₀ pp,prod_range_succ (fun i => ‖(u:ℂ)+t i‖) (j+1)]
    have a := mul_le_mul (prod_le hu (t := t) (n := j) (fun i hi => h i (by omega)))
      (norm_re hu (h (j+1) (by omega)).1).le hu (by positivity)
    linarith

end Newton
end

end AnalyticThickness
