import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Validation of the manuscript's use of the exact integer square root
for a distance computed from rounded Cartesian coordinates. -/

namespace PlaneDiameter.UpperDistance

def pointSq (u v : ℤ × ℤ) : ℕ :=
  ((u.1-v.1)^2 + (u.2-v.2)^2).toNat

def pointDist (u v : ℤ × ℤ) : ℤ := (pointSq u v).sqrt

noncomputable def point (u : ℤ × ℤ) : ℂ := ⟨u.1,u.2⟩

theorem natSqrt_error (n : ℕ) : |Real.sqrt n - (n.sqrt : ℝ)| ≤ 1 := by
  have hl : ((n.sqrt:ℝ)^2) ≤ (n:ℝ) := by exact_mod_cast Nat.sqrt_le' n
  have hR : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ (n:ℝ) by positivity)
  have hn := Real.sqrt_nonneg (n:ℝ)
  have hr : (n.sqrt:ℝ) ≤ Real.sqrt n := by
    by_contra! h
    have hh := mul_self_lt_mul_self hn h
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  by_contra! h
  have hh : ((n.sqrt:ℝ)+1)*((n.sqrt:ℝ)+1) < Real.sqrt n * Real.sqrt n :=
    mul_self_lt_mul_self (by positivity) (by linarith)
  nlinarith

theorem norm_point_sub (u v : ℤ × ℤ) : ‖point u - point v‖ = Real.sqrt (pointSq u v) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  congr 1
  have hi : (pointSq u v : ℤ) = (u.1-v.1)^2 + (u.2-v.2)^2 := by
    unfold pointSq
    exact Int.toNat_of_nonneg (by positivity)
  have hR : (pointSq u v : ℝ) =
      ((u.1:ℝ)-(v.1:ℝ))^2 + ((u.2:ℝ)-(v.2:ℝ))^2 := by exact_mod_cast hi
  rw [hR]
  simp [point, pow_two]

/-- Point coordinates with error at most three units of the output
grid lead to a uniform distance error at most seven units. -/
theorem matrix_error (T : ℕ) (hT : T ≠ 0) (u v : ℤ × ℤ) (x y : ℂ)
    (hx : ‖x - point u/(T:ℂ)‖ ≤ 3/(T:ℝ)) (hy : ‖y - point v/(T:ℂ)‖ ≤ 3/(T:ℝ)) :
    |dist x y - (pointDist u v : ℝ)/T| ≤ 7/(T:ℝ) := by
  have hp : (0:ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
  have hAB : |dist x y - ‖(point u-point v)/(T:ℂ)‖| ≤ 6/(T:ℝ) := by
    rw [dist_eq_norm, sub_div]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show x-y-(point u/(T:ℂ)-point v/(T:ℂ)) =
        (x-point u/(T:ℂ))-(y-point v/(T:ℂ)) by ring]
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have hBD : |‖(point u-point v)/(T:ℂ)‖ - (pointDist u v : ℝ)/T| ≤ 1/(T:ℝ) := by
    rw [Complex.norm_div, Complex.norm_natCast, norm_point_sub, ← sub_div, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (by exact natSqrt_error _) hp.le
  exact (abs_sub_le _ (‖(point u-point v)/(T:ℂ)‖) _).trans
    ((add_le_add hAB hBD).trans_eq (by ring))

end PlaneDiameter.UpperDistance
