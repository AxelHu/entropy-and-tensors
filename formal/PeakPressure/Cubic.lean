import PeakPressure.PeakBound
import Mathlib.Analysis.SpecificLimits.Normed

/-! Track finite overshoot and absorb the exact third-degree loss. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

open Filter

theorem cubic_negligible (A : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, A * (n:ℝ)^3 ≤ dy (e * (n:ℝ)) := by
  have h : 1 < dy e := Real.one_lt_rpow (by norm_num) he
  have h₁ := ((isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) 3 h).const_mul_left A).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h₁] with n hn
  simp only [Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos (dy_pos e) n)] at hn
  rw [dy, Real.rpow_mul_natCast (by norm_num)]
  exact (le_abs_self _).trans hn

def K₀ (C R J U s : ℝ) (T : ℕ) : ℝ :=
  C * (R+(T:ℝ)*J+1) * dy (s*U) * ((T:ℝ)+1)^2

theorem cubic_bound {C R J U s : ℝ} {n : ℕ} (hc : 0 ≤ C) (hr : 0 ≤ R)
    (hj : 0 ≤ J) (hn : 1 ≤ n) (T : ℕ) :
    C * (R+((n*T:ℕ):ℝ)*J+1) * dy (s*((n:ℝ)+U)) * (((n*T:ℕ):ℝ)+1)^2 ≤
      K₀ C R J U s T * (n:ℝ)^3 * dy (s*(n:ℝ)) := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : R+((n*T:ℕ):ℝ)*J+1 ≤ (R+(T:ℝ)*J+1)*n := by
    rw [Nat.cast_mul]
    nlinarith
  have h2 : ((n*T:ℕ):ℝ)+1 ≤ ((T:ℝ)+1)*n := by
    rw [Nat.cast_mul]
    nlinarith
  have h3 := mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc)
      (dy_pos (s*((n:ℝ)+U))).le)
    (pow_le_pow_left₀ (by positivity) h2 2)
    (sq_nonneg _) (mul_nonneg (by positivity) (dy_pos _).le)
  refine h3.trans (le_of_eq ?_)
  rw [mul_add s, dy_add, K₀]
  ring

theorem front_inc {a b : ι → ℝ} {s e : ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (he : 0 ≤ e) (i : ι) : front a b s i ≤ front a b (s+e) i := by
  unfold front
  split <;> split
  · nlinarith [ha i]
  · linarith
  · rename_i h1 h2
    have t := mul_nonneg (sub_nonneg.mpr h2) (ha i)
    have u := mul_nonneg (sub_nonneg.mpr (le_of_not_ge h1)) (hb i)
    nlinarith
  · nlinarith [hb i]

theorem back_inc {a b : ι → ℝ} {s d e : ℝ} (ha : ∀ i, 0 ≤ a i)
    (he : 0 ≤ e) (i : ι) : back a b s d i ≤ back a b (s+e) (d+e) i := by
  unfold back
  nlinarith [ha i]

end PeakPressure
